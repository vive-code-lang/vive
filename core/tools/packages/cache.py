"""One transactional artifact store per package checkout and compiler."""
from contextlib import contextmanager
import fcntl
from hashlib import sha256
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


@contextmanager
def exclusive(path):
    with path.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


class Store:
    """Read one WAL snapshot. Reconcile concurrent builders only at publication."""
    def __init__(self, directory, manifest, compiler):
        # Only the two paths name a store. File stamps still detect edits
        # and a compiler rebuilt in place. A reader pins just this WAL.
        identity = encode([str(manifest), str(compiler)])
        project = directory / sha256(identity.encode()).hexdigest()
        project.mkdir(parents=True, exist_ok=True)
        self.writer = project / "writer.lock"
        self.publisher = directory / "products.lock"
        self.producer_path = project / "emit.lock"
        self.producer = None
        self.waited = None
        self.db = sqlite3.connect(project / "artifacts.sqlite", check_same_thread=False)
        if not self.db.execute("SELECT 1 FROM sqlite_master WHERE name='artifacts'").fetchone():
            with exclusive(self.writer):
                self.db.execute("PRAGMA journal_mode=WAL")
                self.db.execute("CREATE TABLE IF NOT EXISTS artifacts "
                                "(kind TEXT, key TEXT, generation INTEGER, value BLOB, PRIMARY KEY(kind,key))")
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
        with exclusive(self.writer):
            self.db.execute("BEGIN IMMEDIATE")
            if any(self.generation(*key) != gen for key, gen in self.reads.items()):
                self.db.rollback()
                raise CacheRace()
            for kind,key,value in self.pending.execute("SELECT kind,key,value FROM writes"):
                self.db.execute("INSERT OR REPLACE INTO artifacts VALUES (?,?,?,?)",
                                (kind,key,self.reads[kind,key]+1,value))
            self.db.commit()

    def expected(self, kind, key):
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
        # Distinct projects may publish a library and header to the same paths.
        with exclusive(self.writer), exclusive(self.publisher):
            self.db.execute("BEGIN IMMEDIATE")
            if any(self.generation(kind, key) != gen for kind, gen in expected.items()):
                self.db.rollback()
                raise CacheRace()
            sizes = {kind: self._publish_product(kind, key, expected[kind], path) for kind, path in outputs.items()}
            self.db.commit()
            return sizes

    def close(self):
        self.db.close()
        self.pending.close()
        if self.producer is not None:
            self.producer.close()


