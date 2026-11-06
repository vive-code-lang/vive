"""Transactional package artifacts shared by independent projects and compiler processes."""
import fcntl
import json
import os
from pathlib import Path
import sqlite3
import tempfile
import threading

from manifest import encode


def stamp(path):
    s = Path(path).stat()
    return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def file_stamps(paths):
    return {str(p): stamp(p) for p in paths}


def publish(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        try:
            f.write(data)
            f.close()
            os.replace(f.name, path)
        finally:
            Path(f.name).unlink(missing_ok=True)


class CacheRace(Exception):
    pass


class Store:
    """Read one WAL snapshot. Reconcile concurrent builders only at publication."""
    def __init__(self, directory):
        directory.mkdir(parents=True, exist_ok=True)
        self.writer = (directory / "writer.lock").open("a")
        fcntl.flock(self.writer, fcntl.LOCK_EX)
        try:
            self.db = sqlite3.connect(directory / "packages.sqlite", check_same_thread=False)
            self.db.execute("PRAGMA journal_mode=WAL")
            self.db.execute("CREATE TABLE IF NOT EXISTS artifacts "
                            "(kind TEXT, key TEXT, generation INTEGER, value BLOB, PRIMARY KEY(kind,key))")
        finally:
            fcntl.flock(self.writer, fcntl.LOCK_UN)
        self.db.execute("BEGIN")
        self.pending = sqlite3.connect("", check_same_thread=False)
        self.pending.execute("CREATE TABLE writes (kind TEXT,key TEXT,value BLOB,PRIMARY KEY(kind,key))")
        self.reads = {}
        self.lock = threading.Lock()

    def get(self, kind, key, default=None):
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
        written = self.pending.execute("SELECT 1 FROM writes WHERE kind=? AND key=?", (kind,key)).fetchone()
        return self.generation(kind,key) + int(written is not None)

    def publish_library(self, key, expected, path):
        # An unchanged large binary should cost one stat. A replaced or
        # deleted output can be restored from its committed generation.
        marker = str(path.absolute())
        fcntl.flock(self.writer, fcntl.LOCK_EX)
        try:
            self.db.execute("BEGIN IMMEDIATE")
            generation = self.generation("library", key)
            if generation != expected:
                self.db.rollback()
                raise CacheRace()
            row = self.db.execute("SELECT value FROM artifacts WHERE kind='output' AND key=?", (marker,)).fetchone()
            saved = json.loads(row[0]) if row else None
            if saved and path.is_file() and saved == [key,generation,stamp(path)]:
                self.db.commit()
                return path.stat().st_size
            payload, = self.db.execute("SELECT value FROM artifacts WHERE kind='library' AND key=?", (key,)).fetchone()
            publish(path, payload)
            self.db.execute("INSERT OR REPLACE INTO artifacts VALUES ('output',?,?,?)",
                            (marker,self.generation("output",marker)+1,encode([key,generation,stamp(path)])))
            self.db.commit()
            return len(payload)
        finally:
            fcntl.flock(self.writer, fcntl.LOCK_UN)

    def close(self):
        self.db.close()
        self.pending.close()
        self.writer.close()


