# Does one worker per descending key pay for itself?

Compare DefraDB's original Rust `encode_bytes_descending` with three alternatives: the ordinary serial [Surface complement](complement.vive) after ascending encoding; one fresh Rust scoped thread for the right half of the same tail plus foreground execution of the left half; and a Rust writer that complements during escaping. The split tests a scheduling choice, not implemented Surface parallel syntax. All return exactly the same bytes including the prefix, marker, escapes and terminator. No database process, I/O, or index commit is timed.

The application [passes each indexed field and its direction to the encoder](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/keys/datastore/index_key.rs#L130-L134). Use one key per row of the public [Chinook database](https://github.com/lerocha/chinook-database/tree/7f67772503d71ba90f19283c38e93923addb43fa): all track names, album titles and artist names, keeping duplicates, UTF-8 and all original lengths. The fourth population is every attempted label in the [DefraDB four-writer benchmark](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/benches/benches/write_baseline/workload.rs), 256 operations each. That benchmark uses an ascending index; descending is a counterfactual on its actual label format. These are reproducible full index-build or request populations, not a deployment traffic sample. Generated document IDs, timestamps and whole-record lengths do not represent this byte transform.

Set `DEFRADB_RS_GIT` to a Git checkout containing `76e33a06a85d4e5108a59f2aac92070df70e51de`, `TOOLS_CORE` to a matching built Core tree with `surfaceCompiler`, `nativeC` and runtime headers, and `SCRATCH` to a fresh directory. From the Vive root on Linux with Rust 1.98, Clang 18 and Python 3.11+:

```sh
curl -fsSL https://raw.githubusercontent.com/lerocha/chinook-database/7f67772503d71ba90f19283c38e93923addb43fa/ChinookDatabase/DataSources/Chinook_Sqlite.sqlite -o "$SCRATCH/chinook.sqlite"
./benchmarks/bench study defradb-descending-keys -- --chinook "$SCRATCH/chinook.sqlite" \
  --rust-source "$DEFRADB_RS_GIT" --tools-core "$TOOLS_CORE" --cc clang-18 --output "$SCRATCH/run.json"
```

The driver rejects a database hash mismatch. It compiles the original encoder and its constants from Git and exports the serial complement through both native tools. The independent Python oracle escapes zero and complements the entire result; all four arms must match every byte for every row before timing. Empty, zero, `ff`, mixed and all-byte cases also run against stock. Wall time includes constructing the prefix, growth, transformation, consuming the result and dropping it. Retrieval, shuffle, compilation and oracle comparisons are outside the clock. Each seed shuffles the entire cohort; four blocks rotate arm order. Short operations repeat 64 full passes per block and the split runs one, all normalized by keys processed. Each timed pass checks a consumed-output checksum.

Use the per-seed/block paired ratios, not a ratio of independently selected best times. A large consistent loss rules out that treatment here. A small serial or fused difference on one host is grounds for a separate layout and application check, not a language change. [Measured result](../../../results/2026-12-12-descending-keys/README.md).

Add `--batch` to compare another scheduling boundary on all 3,503 tracks.
Both arms use the same serial Vive encoder per key and return a vector of
encoded keys in input order. One arm runs serially; one splits the *keys*
between the caller and one fresh scoped child. Test widths 16, 128, 512
and the entire corpus, including the final partial batch. The serial and
parallel arms both allocate, fill, consume and drop the ordered output.
Each seed checks every output against its input's oracle before timing four
paired blocks: 64 passes for the whole-corpus batch, four for smaller
batches. Empty and singleton batches are correctness controls, not timed
observations. This does not model database
commit, ordering between transactions, a worker pool, or retries.

### Does the whole-batch saving survive insertion and commit?

Use `--postings` instead of `--batch` with the same inputs, SQLite development
headers and `libsqlite3`. Put `TMPDIR` on the filesystem under study. This
mode compares the same two whole-track batches inside a single-writer
SQLite transaction. Keep serial encoding unless the split saves at least
5% at the median and wins every paired block. Even a pass only justifies
testing the actual DefraDB store, not changing the scheduler.

Each arm starts from a fresh empty `WITHOUT ROWID` table. Time `BEGIN
IMMEDIATE` through `COMMIT` with a DELETE journal and FULL synchronization.
Include encoding, insertions in input order, child join and dropping the
key vector. Exclude table creation, preparing the insert, reopening and
checking results. Reopen read-only. Compare every key and ID with an
independent ordering by descending original bytes and ascending input
position for ties. IDs are local to a shuffle, not DefraDB document IDs.
There is one transaction per arm and block. Record the filesystem and
linked SQLite version with the report. This is a storage control, not a
measurement of DefraDB replication, contention or crash recovery.
