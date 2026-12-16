use super::*;

#[test]
fn text_and_spatial_search_share_transactional_visibility_with_json_records() {
    let db = Db::memory();
    db.exec(
        c"CREATE TABLE place(id INTEGER PRIMARY KEY, metadata TEXT);
              CREATE VIRTUAL TABLE search USING fts5(body);
              CREATE VIRTUAL TABLE bounds USING rtree_i32(id,minx,maxx,miny,maxy);
              BEGIN;
              INSERT INTO place VALUES
                (1,'{\"name\":\"North Trail\"}'),(2,'{\"name\":\"South Trail\"}'),
                (3,'{\"name\":\"Museum\"}');
              INSERT INTO search(rowid,body) VALUES
                (1,'forest hiking trail'),(2,'forest hiking trail'),(3,'museum gallery');
              INSERT INTO bounds VALUES(1,0,10,0,10),(2,20,30,20,30),(3,2,4,2,4);
              COMMIT;",
    );
    let query = c"SELECT json_extract(p.metadata,'$.name')
                    FROM place AS p JOIN search ON search.rowid=p.id
                    JOIN bounds AS b ON b.id=p.id
                   WHERE search MATCH '\"hiking trail\"'
                     AND b.minx <= 8 AND b.maxx >= 4
                     AND b.miny <= 8 AND b.maxy >= 4
                   ORDER BY p.id;";
    assert_eq!(db.text(query), b"North Trail");

    db.exec(
        c"SAVEPOINT move;
              UPDATE search SET body='closed for repairs' WHERE rowid=1;
              UPDATE bounds SET minx=5,maxx=6,miny=5,maxy=6 WHERE id=2;
              UPDATE place SET metadata=json_set(metadata,'$.name','Temporary Trail') WHERE id=2;",
    );
    assert_eq!(db.text(query), b"Temporary Trail");
    db.exec(c"ROLLBACK TO move; RELEASE move;");
    assert_eq!(db.text(query), b"North Trail");
    assert_eq!(
        db.text(c"SELECT json_extract(metadata,'$.name') FROM place WHERE id=2"),
        b"South Trail"
    );
    assert_eq!(db.text(c"SELECT rtreecheck('bounds')"), b"ok");
}

#[test]
fn legacy_fts_phrase_index_tracks_updates_and_deletes() {
    let db = Db::memory();
    db.exec(
        c"CREATE VIRTUAL TABLE archive USING fts4(body, tokenize=porter);
              INSERT INTO archive(docid,body) VALUES
                (1,'boats sailing north'),(2,'boat sails south'),(3,'sailing boats');",
    );
    let query = c"SELECT docid FROM archive WHERE archive MATCH '\"boat sail\"' ORDER BY docid;";
    assert_eq!(db.ints(query), [1, 2]);
    db.exec(
        c"BEGIN;
              UPDATE archive SET body='a new boat is ready' WHERE docid=1;
              DELETE FROM archive WHERE docid=2;
              INSERT INTO archive(docid,body) VALUES(4,'the boat sailed');
              COMMIT;",
    );
    assert_eq!(db.ints(query), [4]);
    assert_eq!(
        db.ints(c"SELECT docid FROM archive ORDER BY docid"),
        [1, 3, 4]
    );
}
