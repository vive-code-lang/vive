# DefraDB document-index keys from composed byte modules

The [Surface client](source.vive) builds the primary document key and alias
prefix in a caller-supplied buffer. It imports both the [ascending key
codec](../../../stdlib/be/keys.vive) and [std.be](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/be.vive).
The codec also imports std.be. Both imports must resolve to the same module and
word type. These are the real constructors in the
[pinned storage crate](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/keys/doc_id_index.rs).

A zero ID omits the numeric segment. A nonzero ID uses the ascending encoding
after a slash. An alias prefix ends in another slash. Nine [literal
keys](keys.json) cover the two compact marker boundaries, a long word with
distinct bytes and the maximum 64-bit ID. Each supplies three calls with exact,
extra and one-byte-short space. The short call returns ordinary `Err(0)`
before writing. A 28th call passes mode 2, which traps before writing or
publishing any result.

Run the standalone byte histories and the public Rust constructors separately:

```sh
python3 surface/tests/algorithms/storage-uvarint/document-index/check.py
./benchmarks/bench inputs defradb
python3 surface/tests/algorithms/storage-uvarint/host.py /path/to/defradb.rs inline --document-index
```

The byte replay invokes the ordinary Surface frontend, Core Reference and
native O0/O3 in both call modes. The host command selects `stock`, `core`,
`inline` or `shared`. It uses the existing port patch for the two public
constructors and keeps the upstream alias suffix builder and key consumers.
It also calls the selected route's individual ascending encoder and decoder.

### Observe calls to the port's native worker

`--native-core` in the [pinned Rust port installer](https://github.com/vive-code-lang/defradb/blob/878c07f2efde6d79c19943f4041d1a754576fda6/ports/defradb/port.py)
selects a handwritten Core worker and a Rust binding, not the Surface client
above. To distinguish *linked* from *executed*, use a Linux x86-64 host with
Clang, Rust, GDB and permission to trace a child process:

```sh
python3 -B surface/tests/algorithms/storage-uvarint/document-index/trace-key.py \
  --compiler "$wheel_compiler"
```

The [probe](trace-key.py) retrieves the exact two port blobs from local Vive
Git history and compiles the worker through the wheel's normal native exporter.
It links the unchanged port binding into a small Rust client. The same client
runs with and without a GDB entry breakpoint. The empty input proves zero
hits with the symbol still present. For all nine nonempty packet rows the
breakpoint must observe each expected unsigned `(id, alias)` pair in order,
and the emitted key bytes must match both the literals and the untraced run.
Wheel `5381906282`, Clang 18.1.8: zero hits for zero requests and nine hits
for nine requests, both traced processes exited 0.

The [entry trace](trace-worker.gdb) can also run on a symbol-bearing installed
CLI for a controlled process lifetime. It reports hit arguments and process
exit; keep operational traces private. This probe did not execute a query,
start DefraDB, or test whether the installed CLI actually routes a query
through that worker. Startup-only or dump-only hits do not establish that.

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
