"""Transactional package artifacts shared by independent projects and compiler processes."""
import fcntl
import json
from pathlib import Path
import sqlite3
import sys
import threading
import time

from manifest import encode
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from native_build_inputs import file_stamps, publish, stamp


class CacheRace(Exception):
    pass


class Store:
    """Read one WAL snapshot. Reconcile concurrent builders only at publication."""
    def __init__(self, directory, manifest, compiler):
        directory.mkdir(parents=True, exist_ok=True)
        self.writer = (directory / "writer.lock").open("a")
        fcntl.flock(self.writer, fcntl.LOCK_EX)
        try:
            self.db = sqlite3.connect(directory / "packages.sqlite", check_same_thread=False)
            self.db.execute("PRAGMA journal_mode=WAL")
            self.db.execute("CREATE TABLE IF NOT EXISTS artifacts "
                            "(kind TEXT, key TEXT, generation INTEGER, value BLOB, PRIMARY KEY(kind,key))")
            # Two checkouts can emit the same symbols with different bodies.
            # Rebuilding a compiler in place invalidates its existing entries by stamp.
            identity = encode([str(manifest), str(compiler)])
            self.db.execute("CREATE TABLE IF NOT EXISTS projects (id INTEGER PRIMARY KEY, identity TEXT UNIQUE)")
            row = self.db.execute("SELECT id FROM projects WHERE identity=?", (identity,)).fetchone()
            if row is None:
                project = self.db.execute("INSERT INTO projects(identity) VALUES (?)", (identity,)).lastrowid
                self.db.commit()
            else:
                project, = row
            self.prefix = f"{project}/"
            self.producer_path = directory / f"emit-{project}.lock"
            self.producer = None
            self.waited = None
        finally:
            fcntl.flock(self.writer, fcntl.LOCK_UN)
        self.db.execute("BEGIN")
        self.pending = sqlite3.connect("", check_same_thread=False)
        self.pending.execute("CREATE TABLE writes (kind TEXT,key TEXT,value BLOB,PRIMARY KEY(kind,key))")
        self.reads = {}
        self.lock = threading.Lock()

    def emitter(self, compiler):
        """Only stages that miss the cache need to own this project's next C image."""
        def invoke(*args):
            with self.lock:
                if self.producer is None:
                    self.producer = self.producer_path.open("a")
                    try:
                        fcntl.flock(self.producer, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    except BlockingIOError:
                        # Reopen the read snapshot once the other writer commits.
                        start = time.perf_counter()
                        fcntl.flock(self.producer, fcntl.LOCK_SH)
                        self.waited = time.perf_counter() - start
                if self.waited is not None:
                    raise CacheRace()
            return compiler(*args)

        return invoke

    def get(self, kind, key, default=None):
        key = self.prefix + key
        with self.lock:
            pending = self.pending.execute("SELECT value FROM writes WHERE kind=? AND key=?", (kind,key)).fetchone()
            if pending is not None:
                return pending[0]
            row = self.db.execute("SELECT generation,value FROM artifacts WHERE kind=? AND key=?", (kind,key)).fetchone()
            self.reads[kind,key] = 0 if row is None else row[0]
            return default if row is None else row[1]

    def json(self, kind, key, default=None):
        raw = self.get(kind, key)
        return default if raw is None else json.loads(raw)

    def save(self, kind, key, value):
        key = self.prefix + key
        with self.lock:
            if (kind,key) not in self.reads:
                self.reads[kind,key] = self.generation(kind,key)
            self.pending.execute("INSERT OR REPLACE INTO writes VALUES (?,?,?)", (kind,key,value))

    def generation(self, kind, key):
        row = self.db.execute("SELECT generation FROM artifacts WHERE kind=? AND key=?", (kind,key)).fetchone()
        return 0 if row is None else row[0]

    def commit(self):
        self.db.commit()
        if not self.pending.total_changes:
            return
        fcntl.flock(self.writer, fcntl.LOCK_EX)
        try:
            self.db.execute("BEGIN IMMEDIATE")
            if any(self.generation(*key) != gen for key, gen in self.reads.items()):
                self.db.rollback()
                raise CacheRace()
            for kind,key,value in self.pending.execute("SELECT kind,key,value FROM writes"):
                self.db.execute("INSERT OR REPLACE INTO artifacts VALUES (?,?,?,?)",
                                (kind,key,self.reads[kind,key]+1,value))
            self.db.commit()
        finally:
            fcntl.flock(self.writer, fcntl.LOCK_UN)

    def expected(self, kind, key):
        key = self.prefix + key
        written = self.pending.execute("SELECT 1 FROM writes WHERE kind=? AND key=?", (kind,key)).fetchone()
        return self.generation(kind,key) + int(written is not None)

    def _publish_product(self, kind, key, generation, path):
        # An unchanged artifact costs one stat. Restore a deleted or replaced
        # output from the same committed generation as its companion.
        marker = str(path.absolute())
        row = self.db.execute("SELECT value FROM artifacts WHERE kind='output' AND key=?", (marker,)).fetchone()
        saved = json.loads(row[0]) if row else None
        if saved and path.is_file() and saved == [kind, key, generation, stamp(path)]:
            return path.stat().st_size
        payload, = self.db.execute("SELECT value FROM artifacts WHERE kind=? AND key=?", (kind, key)).fetchone()
        publish(path, payload, executable=kind == "executable")
        self.db.execute("INSERT OR REPLACE INTO artifacts VALUES ('output',?,?,?)",
                        (marker, self.generation("output", marker) + 1, encode([kind, key, generation, stamp(path)])))
        return len(payload)

    def publish_products(self, key, expected, outputs):
        key = self.prefix + key
        fcntl.flock(self.writer, fcntl.LOCK_EX)
        try:
            self.db.execute("BEGIN IMMEDIATE")
            if any(self.generation(kind, key) != gen for kind, gen in expected.items()):
                self.db.rollback()
                raise CacheRace()
            sizes = {kind: self._publish_product(kind, key, expected[kind], path) for kind, path in outputs.items()}
            self.db.commit()
            return sizes
        finally:
            fcntl.flock(self.writer, fcntl.LOCK_UN)

    def close(self):
        self.db.close()
        self.pending.close()
        if self.producer is not None:
            self.producer.close()
        self.writer.close()


