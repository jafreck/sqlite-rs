//! Process-wide hooks for benign allocation failures.

use std::sync::{Arc, RwLock};

pub type BenignMallocHook = Arc<dyn Fn() + Send + Sync>;

#[derive(Default)]
pub struct BenignMallocHooks {
    pub begin: Option<BenignMallocHook>,
    pub end: Option<BenignMallocHook>,
}

static HOOKS: RwLock<BenignMallocHooks> = RwLock::new(BenignMallocHooks {
    begin: None,
    end: None,
});

pub fn benign_malloc_hooks(begin: Option<BenignMallocHook>, end: Option<BenignMallocHook>) {
    replace_hooks(&HOOKS, BenignMallocHooks { begin, end });
}

fn replace_hooks(lock: &RwLock<BenignMallocHooks>, hooks: BenignMallocHooks) {
    let old = std::mem::replace(&mut *lock.write().expect("benign malloc hook lock"), hooks);
    drop(old);
}

fn invoke_hook(lock: &RwLock<BenignMallocHooks>, begin: bool) {
    let hook = {
        let hooks = lock.read().expect("benign malloc hook lock");
        if begin {
            hooks.begin.clone()
        } else {
            hooks.end.clone()
        }
    };
    if let Some(hook) = hook {
        hook();
    }
}

pub fn begin_benign_malloc() {
    invoke_hook(&HOOKS, true);
}

pub fn end_benign_malloc() {
    invoke_hook(&HOOKS, false);
}

pub(crate) fn with_benign_malloc<T>(allocate: impl FnOnce() -> T) -> T {
    struct End;
    impl Drop for End {
        fn drop(&mut self) {
            end_benign_malloc();
        }
    }

    begin_benign_malloc();
    let _end = End;
    allocate()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;

    #[test]
    fn hook_can_replace_registration_during_callback() {
        let hooks = Arc::new(RwLock::new(BenignMallocHooks::default()));
        let events = Arc::new(Mutex::new(Vec::new()));
        replace_hooks(
            &hooks,
            BenignMallocHooks {
                begin: Some(Arc::new({
                    let hooks = Arc::downgrade(&hooks);
                    let events = events.clone();
                    move || {
                        events.lock().unwrap().push("begin");
                        let events = events.clone();
                        replace_hooks(
                            &hooks.upgrade().unwrap(),
                            BenignMallocHooks {
                                begin: None,
                                end: Some(Arc::new(move || events.lock().unwrap().push("end"))),
                            },
                        );
                    }
                })),
                end: None,
            },
        );
        invoke_hook(&hooks, true);
        invoke_hook(&hooks, true);
        invoke_hook(&hooks, false);
        assert_eq!(*events.lock().unwrap(), ["begin", "end"]);
    }
}
