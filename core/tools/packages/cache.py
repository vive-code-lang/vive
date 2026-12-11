"""One transactional artifact store per package and compiler."""
from contextlib import closing, contextmanager
import fcntl
from hashlib import sha256
import json
from pathlib import Path
import sqlite3
import threading
import time

from ..native_build_inputs import file_stamps, files_current, publish, stamp
from .manifest import encode


class CacheRace(Exception):
    pass


@contextmanager
def exclusive(path):
    with path.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def metadata_key(value):
    return sha256(encode(value).encode()).hexdigest()


def namespace(directory, manifest, compiler, name=None):
    # A (package identity, key) pair cannot collide with a manifest path.
    return directory / metadata_key([name if name is not None else str(manifest), str(compiler)])


SCHEMA = ("CREATE TABLE IF NOT EXISTS artifacts "
          "(kind TEXT, key TEXT, generation INTEGER, value BLOB, PRIMARY KEY(kind,key))")


def initialized(db):
    return db.execute("SELECT 1 FROM sqlite_master WHERE name='artifacts'").fetchone() is not None


def populated(db):
    return db.execute("SELECT 1 FROM artifacts LIMIT 1").fetchone() is not None


def snapshot(project):
    """Pin one committed seed without creating a store on a miss."""
    path = project / "artifacts.sqlite"
    if not path.is_file():
        return None
    db = sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, check_same_thread=False)
    db.execute("BEGIN")
    if initialized(db) and populated(db):
        return db
    db.close()
    return None


def open_store(project, writer, seed, trial):
    if trial:
        db = snapshot(seed)
        if db is not None:
            return db, "read"
        db = sqlite3.connect(":memory:", check_same_thread=False)
        db.execute(SCHEMA)
        return db, "missing"

    project.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(project / "artifacts.sqlite", check_same_thread=False)
    status = "local"
    if not initialized(db) or (seed and not populated(db)):
        with exclusive(writer):
            if not initialized(db):
                db.execute("PRAGMA journal_mode=WAL")
                db.execute(SCHEMA)
            # Copy all generations together. Never replace local work.
            if seed and not populated(db):
                previous = snapshot(seed)
                status = "missing" if previous is None else "copied"
                if previous is not None:
                    with closing(previous):
                        previous.backup(db)
    db.execute("BEGIN")
    return db, status


class Store:
    """Read one WAL snapshot. Reconcile concurrent builders only at publication."""
    def __init__(self, directory, manifest, compiler, *, seed=None, trial=False, name=None):
        project = namespace(directory, manifest, compiler, name)
        source = namespace(directory, seed, compiler) if seed else None
        if not trial and project == source:
            source = None
        self.cache_entry = project.name
        self.writer = project / "writer.lock"
        self.publisher = directory / "products.lock"
        self.producer_path = project / "emit.lock"
        self.producer = None
        self.waited = None
        self.db, self.seed_status = open_store(project, self.writer, source, trial)
        self.snapshot_version = self.db.execute("PRAGMA data_version").fetchone()[0]
        self.pending = None
        self.reads = {}
        self.writes = set()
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
        name = (kind, key)
        with self.lock:
            if name in self.writes:
                return self.pending.execute("SELECT value FROM writes WHERE kind=? AND key=?", name).fetchone()[0]
            row = self.db.execute("SELECT generation,value FROM artifacts WHERE kind=? AND key=?", name).fetchone()
            self.reads[name] = 0 if row is None else row[0]
            return default if row is None else row[1]

    def json(self, kind, key, default=None):
        raw = self.get(kind, key)
        return default if raw is None else json.loads(raw)

    def save(self, kind, key, value):
        name = (kind, key)
        with self.lock:
            self._observe(name)
            if self.pending is None:
                db = sqlite3.connect("", check_same_thread=False)
                db.execute("CREATE TABLE writes (kind TEXT,key TEXT,value BLOB,PRIMARY KEY(kind,key))")
                self.pending = db
            self.pending.execute("INSERT OR REPLACE INTO writes VALUES (?,?,?)", (kind, key, value))
            self.writes.add(name)

    def save_if_changed(self, kind, key, value):
        if value == self.get(kind, key):
            return False
        self.save(kind, key, value)
        return True

    def generation(self, kind, key):
        row = self.db.execute("SELECT generation FROM artifacts WHERE kind=? AND key=?", (kind,key)).fetchone()
        return 0 if row is None else row[0]

    def _observe(self, name):
        if name not in self.reads:
            self.reads[name] = self.generation(*name)
        return self.reads[name]

    def expected(self, kind, key):
        """A plan can depend on a generation without loading its payload."""
        name = (kind, key)
        with self.lock:
            return self._observe(name) + (name in self.writes)

    def derive(self, kind, key, source, compute):
        """Memoize a projection of one artifact at its current generation."""
        generation = self.expected(source, key)
        saved = self.json(kind, key)
        if saved and saved[0] == generation:
            return saved[1]
        value = compute()
        self.save(kind, key, encode([generation, value]))
        return value

    def commit(self):
        self.db.commit()
        if self.pending is None:
            return
        with exclusive(self.writer):
            self.db.execute("BEGIN IMMEDIATE")
            # Compare on the same connection after acquiring the SQLite writer.
            # Only a competing commit can have changed a generation we read.
            version = self.db.execute("PRAGMA data_version").fetchone()[0]
            if version != self.snapshot_version and any(self.generation(*key) != gen for key, gen in self.reads.items()):
                self.db.rollback()
                raise CacheRace()
            for kind,key,value in self.pending.execute("SELECT kind,key,value FROM writes"):
                self.db.execute("INSERT OR REPLACE INTO artifacts VALUES (?,?,?,?)",
                                (kind,key,self.reads[kind,key]+1,value))
            self.db.commit()

    def _publish_product(self, kind, key, generation, path):
        # An unchanged artifact costs one stat. Restore a deleted or replaced
        # output from the same committed generation as its companion.
        marker = str(path.absolute())
        row = self.db.execute("SELECT value FROM artifacts WHERE kind='output' AND key=?", (marker,)).fetchone()
        identity = [kind, key, generation]
        if row:
            *saved, product_stamp = json.loads(row[0])
            if saved == identity and files_current({marker: product_stamp}):
                return product_stamp[2]
        payload, = self.db.execute("SELECT value FROM artifacts WHERE kind=? AND key=?", (kind, key)).fetchone()
        publish(path, payload, executable=kind == "executable")
        self.db.execute("INSERT OR REPLACE INTO artifacts VALUES ('output',?,?,?)",
                        (marker, self.generation("output", marker) + 1, encode([*identity, stamp(path)])))
        return len(payload)

    def publish_trial(self, key, outputs):
        """Publish from this trial's pending writes and pinned snapshot."""
        self.publisher.parent.mkdir(parents=True, exist_ok=True)
        with exclusive(self.publisher):
            sizes = {}
            for kind, path in outputs.items():
                payload = self.get(kind, key)
                publish(path, payload, executable=kind == "executable")
                sizes[kind] = len(payload)
            return sizes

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
        if self.pending is not None:
            self.pending.close()
        if self.producer is not None:
            self.producer.close()


