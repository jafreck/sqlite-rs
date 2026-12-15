use crate::connection::Handle;
use crate::library::{c_bytes, code, misuse, sqlite3_malloc64, take_allocation, CAllocation};
use crate::sqlite3::{sqlite3, SQLITE_SERIALIZE_NOCOPY};
use core::sqliteint::{DbError, DbResult, ResultCode};
use std::ffi::{c_char, c_int, c_uchar, c_uint};
use std::sync::Arc;
use std::{ptr, slice};
use storage::memdb::{DeserializeFlags, ImageBuffer, MemImage, SerializeMode, SerializedBytes};

#[derive(Debug)]
struct ForeignImage {
    data: *mut u8,
    initialized: usize,
    capacity: usize,
    owner: Option<CAllocation>,
}

// The C caller lends the buffer for the database lifetime and may not alter
// it during that time. The VFS serializes writes; snapshots are read-only.
unsafe impl Send for ForeignImage {}
unsafe impl Sync for ForeignImage {}

impl AsRef<[u8]> for ForeignImage {
    fn as_ref(&self) -> &[u8] {
        unsafe { slice::from_raw_parts(self.data, self.initialized) }
    }
}

impl ImageBuffer for ForeignImage {
    fn capacity(&self) -> usize {
        self.capacity
    }

    fn grow(&mut self, size: usize) -> DbResult<()> {
        let oom = || DbError::new(ResultCode::NOMEM, "cannot grow deserialized image");
        let owner = if let Some(owner) = self.owner.take() {
            let (owner, resized) = owner.resize(size as u64);
            self.owner = Some(owner);
            if !resized {
                return Err(oom());
            }
            self.owner.as_mut().expect("resized image allocation")
        } else {
            debug_assert_eq!(self.initialized, 0);
            let data = sqlite3_malloc64(size as u64);
            self.owner.insert(take_allocation(data).ok_or_else(oom)?)
        };
        self.data = owner.pointer().cast();
        self.capacity = size;
        Ok(())
    }

    fn writable_prefix(&mut self, len: usize) -> &mut [u8] {
        assert!(len <= self.capacity);
        if len > self.initialized {
            unsafe {
                self.data
                    .add(self.initialized)
                    .write_bytes(0, len - self.initialized)
            };
            self.initialized = len;
        }
        unsafe { slice::from_raw_parts_mut(self.data, len) }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_deserialize(
    db: *mut sqlite3,
    schema: *const c_char,
    data: *mut c_uchar,
    size: i64,
    capacity: i64,
    flags: c_uint,
) -> c_int {
    let flags = DeserializeFlags::from_bits(flags);
    let free_on_close = flags.contains(DeserializeFlags::FREE_ON_CLOSE);
    let owner = if free_on_close && !data.is_null() {
        let Some(owner) = take_allocation(data.cast()) else {
            return misuse("deserialize FREEONCLOSE requires a SQLite allocation");
        };
        Some(owner)
    } else {
        None
    };
    let Some(db) = (unsafe { Handle::get(db) }) else {
        return misuse("deserialize requires a connection");
    };
    if size < 0
        || size > capacity
        || capacity > isize::MAX as i64
        || data.is_null() && capacity != 0
        || owner
            .as_ref()
            .is_some_and(|owner| owner.size() < capacity as usize)
        || flags.contains(DeserializeFlags::RESIZABLE) && !free_on_close
    {
        return misuse("invalid deserialized image buffer");
    }
    let buffer = ForeignImage {
        data: if data.is_null() {
            ptr::NonNull::dangling().as_ptr()
        } else {
            data
        },
        initialized: size as usize,
        capacity: capacity as usize,
        owner,
    };
    let image = MemImage::with_buffer(Arc::new(buffer), size, flags);
    code(image.and_then(|image| {
        db.lock()
            .runtime
            .deserialize(unsafe { c_bytes(schema) }, image)
    }))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn sqlite3_serialize(
    db: *mut sqlite3,
    schema: *const c_char,
    size_out: *mut i64,
    flags: c_uint,
) -> *mut c_uchar {
    let mut size = -1;
    let Some(db) = (unsafe { Handle::get(db) }) else {
        misuse("serialize requires a connection");
        if !size_out.is_null() {
            unsafe { size_out.write(size) };
        }
        return ptr::null_mut();
    };
    let mode = if flags & SQLITE_SERIALIZE_NOCOPY as c_uint != 0 {
        SerializeMode::NoCopy
    } else {
        SerializeMode::Copy
    };
    let result = db
        .lock()
        .runtime
        .serialize(unsafe { c_bytes(schema) }, mode, &mut size);
    if !size_out.is_null() {
        unsafe { size_out.write(size) };
    }
    match result {
        Ok(Some(SerializedBytes::Owned(image))) => {
            let data = sqlite3_malloc64(image.len() as u64).cast::<u8>();
            if !data.is_null() {
                unsafe { ptr::copy_nonoverlapping(image.as_ptr(), data, image.len()) };
            }
            data
        }
        Ok(Some(SerializedBytes::Borrowed(view))) => view.as_ref().as_ptr().cast_mut(),
        Ok(None) => ptr::null_mut(),
        Err(error) => {
            if error.code == ResultCode::MISUSE {
                misuse("serialize requires an open connection");
            }
            ptr::null_mut()
        }
    }
}
