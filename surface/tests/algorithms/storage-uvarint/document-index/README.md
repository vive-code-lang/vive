# DefraDB document-index keys

The [client](source.vive) writes a four-byte prefix and appends the
[ascending storage key](../../../stdlib/be/keys.vive) for a nonzero
ID. An alias uses the reverse prefix and ends with a slash. The
[Rust binding](binding.rs) provides enough space for the longest key.

<!-- vive:run -->
```sh
./vive run surface/tests/algorithms/storage-uvarint/document-index/source.vive --entry build --inputs hex:ffffffffffffffffffff 2288 1
```

```json
{"status":"ok","result":[0,9],"mutableBytes":[[47,100,47,114,47,249,8,240,47,255]]}
```

A short destination returns `1, 0`. An alias outside 0 through 1
refuses before any output. Neither case changes the buffer.

```sh
python3 surface/tests/algorithms/storage-uvarint/document-index/check.py /tmp/vive-doc-keys
```

The [runner](check.py) uses nine [literal keys](keys.json) with exact,
spare and short destinations, plus an invalid alias. It checks the
source and a relocated bundle in Reference and native C. The
[crate replay](../README.md#run-the-pinned-rust-crate) exercises both
public constructors through the generated bindings.

## Observe calls to the port's native worker

The Rust port's `--native-core` installer selects a handwritten Core
worker and its Rust binding. The Surface client above is a separate
implementation. Both probes below use a Linux x86-64 host, GDB and
permission to trace a child process.

### Check the binding

Set `port` to the migrated DefraDB checkout used by the installer and
`native_c` to its matching Vive native exporter. The [probe](trace-key.py)
compiles `ports/defradb/doc_index_key/key.vive` and links the adjacent
`binding.rs` into a small Rust client. It needs Clang and Rust.

```sh
python3 -B surface/tests/algorithms/storage-uvarint/document-index/trace-key.py \
  "$port" --compiler "$native_c"
```

The empty input must produce zero entries with the symbol still linked.
For all nine packet rows, the [breakpoint](trace-worker.gdb) must see
the expected unsigned `(id, alias)` pairs in order. The emitted keys
must match the literals and the untraced run.

### Trace indexed reads inside the installed CLI

First run the [matched Rust CLI comparison](../../../../../docs/vive/10-defradb-parity.md#does-changing-one-posting-preserve-its-same-label-sibling).
Use the same installed executable and the pinned observer directory
from that run. GDB needs Python support and the CLI must retain the
`vive_doc_index_key` symbol. Debug information supplies caller locations.

```sh
python3 -B surface/tests/algorithms/storage-uvarint/document-index/trace-cli.py \
  "$installed" "$out/oracle"
```

The [replay](trace-cli.py) runs the same two-document history twice in
fresh stores, once under GDB. It compares the exact rows, IDs, catalog,
index fetches and exits. The [observer](trace-calls.py) counts native
entries during startup, each request, shutdown and the intervals between
requests. The report shows Rust call sites for filter requests and counts
`@explain(type: execute)` requests separately. The matched CLI comparison
inspects postings in closed stores.
This trace starts no dumper. Keep operational traces private.

In the Linux `super-dev` build with Rust DefraDB `76e33a06`, migrated
port `878c07f2`, Vive `fce7d23ac5`, `--native-core` and `--surface`,
GDB 15.1 observed 37 entries across three clean server lifetimes.
The five filter requests accounted for 1, 4, 4, 2 and 2 entries.
The first ran before index creation. For each of the six indexed
results, the Rust fetcher called the worker once to resolve the short ID
and once to fetch the document. All 37 calls encoded short-ID mappings
(`alias = 0`). Startup and shutdown used none. This result identifies the encoder's
role in one workload. Rust still owns the index scan, ordering and store.

## Earlier qualification

See the [original client and commands](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/algorithms/storage-uvarint/document-index/README.md)
for the revision and configuration of these receipts.

The earlier [binding replay](https://github.com/vive-code-lang/vive/blob/96093d5df3705b6a72df7e3c75d3a39afe5f436f/surface/tests/algorithms/storage-uvarint/document-index/trace-key.py)
retrieved the two historical port blobs from Git. Wheel `5381906282`
and Clang 18.1.8 recorded zero entries for zero requests and nine
entries for nine requests. Both traced clients exited 0.

The historical pre-admission control at `432303ab9` rejects the three-module client with
`S_VIEW` during checking. The two-module codec remains usable. The stock and
handwritten Core host routes each passed 26 Rust tests on Darwin arm64.
That original refusal remains retained; the production module-composition
implementation `004915250` now admits the unchanged client.

The [application issue](https://github.com/vive-code-lang/vive/issues/391)
tracks that replay. The [pre-admission controls](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/composed-byte-client-controls-20261113.tar.gz)
include the original refusal, public Rust baselines and two smaller module
graphs. Those two examples write a byte prefix before either a recoverable
error or a trap in the next imported call. An isolated compiler experiment
produced six checked Core graphs for the three clients. The graphs passed
80 Reference and 160 native observations in total, and each document-key graph
passed 13 tests in the real Rust crate. The experiment bypassed the
production frontend's module-graph restriction.

```sh
python3 scripts/artifacts.py restore composed-byte-client-controls --from release
packet=.research-cache/evidence/pattern-in-scope/composed-byte-client-controls-20261113
python3 -O "$packet/review_saved.py" "$packet"
```

## Production Linux integration

With Source module admission `004915250` and published recovery `f1bbed9f6`,
the ordinary standalone replay exits 0: 28 unchanged literal histories yield
56 Reference / 112 GCC O0/O3 native observations. This TemporaryDirectory run
retains its stdout/stderr/exit receipt, not separate generated byte transcripts.

The actual Rust-host replay also exits 0 for **stock, handwritten Core, Surface
inline and Surface shared**. Each route passes the same **26 Rust tests**:
1 borrowed-suffix, 2 canonical key roundtrip, 3 upstream codec, 11 utility and
9 document-index tests. These repeated test names are route comparisons, not
104 independent policies. The existing wrapper installs both public key
constructors and codec reader/writer in an isolated archive of the pinned Rust
revision; no adjacent checkout was edited. Rust/Cargo 1.98.0, Linux x86_64,
two build jobs, debug information disabled; the prebuilt Core tools retain their
separate provenance. Source inputs were verified unchanged after all routes.
This is actual application substitution without the earlier scratch-frontend
bypass, with no fresh-Core, performance or full-database parity claim.

Raw receipts: `/tmp/vive-document-key-host-391-1113` plus sibling process exits.
Generated upstream copies used TemporaryDirectory and are not retained. The
owned Cargo target was cleaned after all routes and consumers finished,
recovering **1,310,523,392 allocated bytes**. The first clean refused a missing
cache marker (exit 101); its receipt remains. After checking exact ownership,
recorded target identity and inactive consumers, the standard marker was repaired
and `cargo clean --manifest-path ... --target-dir ...` exited 0 with no outputs
remaining. Shared caches, installed tools and sources were preserved.
The immutable [evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
retains `document-key-host-linux-20261113.tar.gz`: 40 files / 70,701 bytes
(24,153 compressed), SHA256
`49697130ce30b6052955da46ecb631e589ebc50b4112579f571819ce27d5fc1b`.
It preserves compact route/standalone receipts, the driver, both cleanup attempts
and exact Git source pins. All 51 recorded input hashes match producing revision
`f1bbed9f6`; source reconstruction uses the pinned upstream, committed host,
fixtures, patch and lockfile. Post-run Core digests match the earlier retained
capture; no during-run tool guard or fresh build follows. Fresh download, exact
member bytes/modes/digests, catalog restore and optimized saved inspection exit 0.
The saved reader executes no target.
[Compact retention summary](../../../../../docs/research/results/document-key-host-linux.json).

```sh
python3 scripts/artifacts.py restore document-key-host-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/document-key-host-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/document-key-host-linux-20261113
```

## Darwin arm64 replay

At `5a5bf724a`, the ordinary document-key replay exited 0. Its 28 frozen
histories passed 56 Reference and 112 Apple Clang O0/O3 observations. The
two `host.py --document-index` runs on the pinned Rust 1.99.1 storage crate
each exited 0 and passed all 26 tests. These reuse the Linux inputs. The
[combined Darwin packet](../../ico-bitmap/README.md) includes the process
exits and per-binary Cargo results.
