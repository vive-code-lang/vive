# DefraDB as the final acceptance workload

The original acceptance plan asked whether Vive could reduce installed size while preserving database behavior and throughput. The baseline pins below identify the engines used to define equivalent features. For the components that run through DefraDB's callers, see the [port guide](https://github.com/vive-code-lang/defradb). For the stock-engine comparison developed from the workflow below, use the [indexed reopen protocol](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/tests/upstream/INDEXED-REOPEN.md).

## Baseline identity

Public commits inspected on 2026-10-24:

- Go: `a19570c8200a4e4d98fb572183157e828379cb98`.
- Rust: `53981f6b4b1b73bdcb5acfa793e49c1aeca01b14`.

[Snapshot metadata](data/defra-snapshots.json) includes source links and hashes. Local adjacent checkouts are older and were inspected read-only, not substituted. The Rust README claims Go v1.0.0-rc1 compatibility; that does not prove equivalence to the pinned Go HEAD. Establish and publish actual test compatibility before using either baseline as an oracle.

The [pinned Rust manifest](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/Cargo.toml) requires Rust 1.98 and already includes size-sensitive dependency settings, LTO, stripping and overflow checks. The initial kernel research used rustc 1.87. The [application baseline follow-up](15-defra-baselines.md) installs/selects Rust 1.98 and Go 1.26.10, builds the pinned sources, and records exact file sizes and executed checks. Source requirements and locks remain intact. Compilation and smoke tests do not establish full feature parity.

## Proposed first workflow for #25

Use the [separate-store replay](https://github.com/vive-code-lang/defradb/blob/878c07f2efde6d79c19943f4041d1a754576fda6/ports/defradb/tests/upstream/indexed_reopen_stock.py)
as the starting corpus for [the joint oracle decision](https://github.com/vive-code-lang/vive/issues/25).
It creates `Entries { seq: Int, label: String }`, inserts `(1, before)` and
creates an index on `label`. After closing and reopening, it updates that
same document to `(1, after)` and inserts `(2, other)`. On the final reopen,
`before` is absent, the `after` and `other` lookups return their respective
IDs and values, and a read ordered by `seq` returns both rows in order.
Record the creation IDs and verify their stability on update and reopen.
Compare exact IDs across engines only if the approved schema and identity
contract require that equality.

Run the common logical history separately in clean stores with the agreed
stock Go and Rust binaries. Capture each engine's selected `by_label` index
and indexed work on positive lookups. Contrast the same predicate before index
creation and check the missing old label after the update. Compare active
postings through an engine-appropriate observer. The old posting must become
inactive and the two current postings must resolve to the updated and inserted
IDs. Record any retained versions or tombstones with the corresponding engine's
storage rules. For each run, retain the exact source commit, executable digest,
feature flags, clean shutdown and restart receipts, rows, and physical observations. If the two stock engines disagree,
retain both results and ask the owners to resolve the expected behavior before
using the history to grade a candidate.

The existing Rust fixture cross-opens one Regolith store between the original
and a [partially ported Rust CLI](https://github.com/vive-code-lang/defradb) at pin
`76e33a06a85d4e5108a59f2aac92070df70e51de`. It exercises collection ID 240,
checks `indexFetches`, and compares rendered postings from `server-dump`.
Keep that storage-format control. The first Go/Rust comparison uses separate
stores until cross-engine file compatibility has its own agreed contract.
The historical pins above and the Rust-port pin refer to different builds.

The [bounded Vive document service](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/natural_rest_server/README.md)
provides a separate write/reopen control with checked schema, document
operations and query projection behind a C HTTP and journal host. It has no
public secondary-index route or indexed predicate. Keep it as a control;
the indexed Rust-hosted port is the selected development target. This
selection does not grant the service an index or establish full acceptance.
The [stock evidence map](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/tests/upstream/INDEXED-REOPEN.md)
maps the existing Rust cross-open assertions to the observations each stock
engine needs to supply.

At Vive `6bc97b910`, the Lean 4.19.0 compiler build and the service build with
Clang 18.1.8 exited 0. The [configured document example](https://github.com/vive-code-lang/vive/blob/6bc97b9104878d72937d7152fdc2b979cfb842a6/ports/defradb/natural_rest_server/example.py),
[batch example](https://github.com/vive-code-lang/vive/blob/6bc97b9104878d72937d7152fdc2b979cfb842a6/ports/defradb/natural_rest_server/batch_example.py) and
[registry group example](https://github.com/vive-code-lang/vive/blob/6bc97b9104878d72937d7152fdc2b979cfb842a6/ports/defradb/natural_rest_server/registry_group_reopen.py)
each exited 0 against that service. They observed a stable ID and updated
value after reopen, no journal change after a refused batch, successful batch
values after reopen, and rejection of duplicate physical collection ownership.
The Go and Rust release probes below concern the indexed history, not that service.

### Selected release controls and their limits

For the **compatibility** lane, the full Linux x86-64 Go v1.0.0-rc1 and Rust
v0.20.0 release CLIs both completed the history, including the two active
posting sets. The Go binary was used as downloaded; the **observer**, not the
engine, needed a one-line change. For the **current release** lane, Go v1.2.0
completed the logical history and indexed work but did not qualify the physical
observations with this observer. Neither result is full acceptance.

| Upstream release | Tag commit | Download checked (SHA-256) |
| --- | --- | --- |
| [Go v1.0.0-rc1](https://github.com/sourcenetwork/defradb/releases/tag/v1.0.0-rc1) | `668b59dc3f2632061d2f85a262e8615db3a004eb` | `defradb_1.0.0-rc1_linux_x86_64`: `49474d6062c6952aef1742dea191b9aea34aacc5b8a9abdd1054a61d387f931c` |
| [Go v1.2.0](https://github.com/sourcenetwork/defradb/releases/tag/v1.2.0) | `e152b5cab59d80c3e199a38de8231ff64cc35b2a` | `defradb_1.2.0_linux_x86_64`: `b8ee87e06f98101561914ce4dc2654d0ac6aa7b7d158f3a26200e8f0dc8d3f50` |
| [Rust v0.20.0](https://github.com/sourcenetwork/defradb.rs/releases/tag/v0.20.0) | `27342659b06960e3a3f86c2c8117aa86755e0198` | `defra_v0.20.0_linux_amd64.tar.gz`: `654ecc7e48c88744a2d0bb3bd4697de95eec6b806b258c4ee2a639a871236c29`; extracted `defra`: `c86682aa7c65bfca1759279159d24717264f479d187d56574a01a1c2b4b0ac99` |

The Go executables matched their releases' checksum files. `go version -m`
reported the matching tag commits **and `vcs.modified=true` on both**.
The checksums identify the upstream-distributed bytes; the dirty-tree marker
does not invalidate that identity, but reproducing those bytes from a clean
tag checkout is a separate, untested claim. rc1 used
Go 1.25.5 with `playground,telemetry`; v1.2.0 used Go 1.26.10 with
`explorer,telemetry`. The Rust archive matched the GitHub release asset digest;
its source-tree state and build flags were not independently established.
The [Rust release README](https://github.com/sourcenetwork/defradb.rs/blob/27342659b06960e3a3f86c2c8117aa86755e0198/README.md)
names Go rc1, but the [release's parity-job and FFI pins](https://github.com/sourcenetwork/defradb.rs/blob/27342659b06960e3a3f86c2c8117aa86755e0198/crates/defra-version/src/lib.rs)
are distinct: the Go engine pin resolves to `53f0e76a32d1761e3396a88ce607ebc3e37baa5a`
(no release tag specified), and the FFI test client is `c4b4e2c623b8c25e22f7972370bf2ffdcdfd30d1`.
Neither is a synonym for the measured rc1 binary.

**Replay the compatibility pair.** Use Python 3.11+ on Linux, the assets above
(check `sha256sum` before executing), and a checkout of `vive-code-lang/defradb`
at `878c07f2efde6d79c19943f4041d1a754576fda6`. From its root, set `work`
to an absolute scratch directory containing the executable Go asset and the
extracted Rust `defra`. Choose fresh output paths; the runner starts local
servers and stops each before inspecting its disposable store copy. The
[Go observer](https://github.com/vive-code-lang/defradb/blob/878c07f2efde6d79c19943f4041d1a754576fda6/ports/defradb/tests/upstream/go_index_postings.py)
expects an empty string as posting payload; rc1 dumps JSON `null`. Make a
release-specific copy with that exact check. Do not loosen the key or ID checks.

```sh
d=ports/defradb/tests/upstream
cp "$d/indexed_reopen_stock.py" "$d/http_replication.py" "$work/"
sed "s/match is not None and value == ''/match is not None and value is None/" \
  "$d/go_index_postings.py" > "$work/rc1_postings.py"
chmod +x "$work/rc1_postings.py"
echo "e14dd31cdcf45925cb2184b34f00db3155bb45583bada11630eb0d556b131a65  $work/rc1_postings.py" | sha256sum -c - || exit 1
python3 "$d/indexed_reopen_stock.py" "$work/defradb_1.0.0-rc1_linux_x86_64" \
  --engine go --source-revision 668b59dc3f2632061d2f85a262e8615db3a004eb \
  --source-state modified --build-flag=-tags=playground,telemetry \
  --posting-observer "$work/rc1_postings.py" --output "$work/go-rc1"
python3 "$d/indexed_reopen_stock.py" "$work/defra" --engine rust \
  --source-revision 27342659b06960e3a3f86c2c8117aa86755e0198 --source-state unknown \
  --posting-observer "$d/rust_index_postings.py" --output "$work/rust-release"
```

The [machine-readable receipts](results/defradb-stock-reopen-20261211.json)
summarize the runs dated December 11, 2026 in the producer's UTC−05:00
logs (December 12 UTC). Both compatibility replays exited 0 (`observed`): each reported fetches
`[0,1,1,1,1]`, a sole `by_label` index, the expected post-update rows and
stable original ID, the two expected active posting sets by document role,
and three clean shutdowns. The literal IDs differed across these releases.
Go's two snapshot nodes and dump commands, and the two
[Rust observer](https://github.com/vive-code-lang/defradb/blob/878c07f2efde6d79c19943f4041d1a754576fda6/ports/defradb/tests/upstream/rust_index_postings.py)
dumps, exited 0. With the original Go observer rc1 exited 1 at the first
posting check; without an observer it exited 2 (`partial`).

**Why the original current-lane runner stayed partial.** On v1.2.0 the unchanged runner exited 1:
`client index new` rejected `--no-keyring`. Dropping that flag from client
commands only (keeping it on `start`) gave exit 2 without the observer: the
same five fetch counts, correct rows and IDs across both reopens, three clean
shutdowns. `index list` returned one `Entries` entry with `Description.Name`
equal to `by_label`; the runner expects `Name` at the top level and therefore
did not qualify index identity. With the client flag removed from the snapshot
dump as well, the observer exited 1: the index metadata now includes `Kind`
and `KindDescription`, and the dump renders the posting's encoded document
short ID as a replacement character, not the literal document ID. Do not infer
the physical mapping from the successful query. Instead, observe the two
closed stores independently as described below.

**Development decision for [#25](https://github.com/vive-code-lang/vive/issues/25):**
use the checksum-identified release bytes for stock compatibility, and the
byte-preserving observer for v1.2.0. Do not require a clean-source rebuild to
replay a stock release, or treat a release hash as proof of reproducible
compilation. The Vive integration workstream maintains the two local readers,
role comparison and receipts; use the port corpus at its pinned revision
without assuming its maintainers have accepted new ownership. A port corpus
transfer or wider acceptance decision is separate. The observations exclude
retained versions, tombstones and cross-store format compatibility.

### Check v1.2.0 postings without interpreting lossy log output

The [physical receipt](results/defradb-current-postings-20261211.json) records
`before -> original` at the first shutdown and exactly `after -> original`,
`other -> inserted` at the second. This is a separate observation: the
capture runner still exited **2**, the [offline verifier](../../experiments/defra_current_postings.py)
exited **0**. It did not alter the stock Go executable or promote the runner's
unqualified fields.

Use a clean Linux scratch directory, Python 3.11+, and `unshare -Urn` support.
From the Vive root set `vive=$PWD`, `port` to the absolute path of the port
checkout pinned above, and `work` to an absolute scratch directory. Place the
verified full Go v1.2.0 executable in `$work` under its release filename.
Use the Linux amd64 [Badger v4.9.6 release](https://github.com/dgraph-io/badger/releases/tag/v4.9.6),
matching the [engine dependency](https://github.com/sourcenetwork/defradb/blob/e152b5cab59d80c3e199a38de8231ff64cc35b2a/go.mod).
The reader's [pinned implementation](https://github.com/dgraph-io/badger/blob/fbd8d2eefad8be8757249767255faf989945b599/badger/cmd/info.go)
prints keys in hex and exact values as byte lists. It starts a debug listener;
the verifier isolates it in a private network namespace. No build is needed.

```sh
set -eu
cd "$work"
asset=badger-linux-amd64.tar.gz
curl -fsSLo "$asset" "https://github.com/dgraph-io/badger/releases/download/v4.9.6/$asset"
echo "1e4a63fe7a296e3294b1de15b6e66c0acd4745fa5a455cec0a6939213fd2657d  $asset" | sha256sum -c -
tar -xzf "$asset" badger-linux-amd64
echo 'ad2667263393fa7d5cb112e795a1c32daf146ebd1ec770d33089768db3f10ced  badger-linux-amd64' | sha256sum -c -
echo 'b8ee87e06f98101561914ce4dc2654d0ac6aa7b7d158f3a26200e8f0dc8d3f50  defradb_1.2.0_linux_x86_64' | sha256sum -c -
chmod +x defradb_1.2.0_linux_x86_64
d="$port/ports/defradb/tests/upstream"
cp "$d/http_replication.py" .
sed -e "/^ *flags = /s/'--no-keyring', //" \
    -e '/^    def postings(stage,/a\        import shutil; shutil.copytree(store / "data", output / stage)' \
    "$d/indexed_reopen_stock.py" > capture.py
echo '90b22e8194cd59764faa6fa820620f4962611f457ba2e31adeb31f0790e3543f  capture.py' | sha256sum -c -
rc=0
python3 capture.py "$work/defradb_1.2.0_linux_x86_64" --engine go \
  --source-revision e152b5cab59d80c3e199a38de8231ff64cc35b2a --source-state modified \
  --build-flag=-tags=explorer,telemetry --output "$work/current" || rc=$?
test "$rc" -eq 2
python3 "$vive/experiments/defra_current_postings.py" "$work/badger-linux-amd64" "$work/current" > current.json
cmp current.json "$vive/docs/vive/results/defradb-current-postings-20261211.json"
```

The capture removes only the unsupported *client* flag and copies closed
`data` directories at the two existing observer boundaries. The verifier
enumerates the latest visible keys of each copy in read-only mode. It checks
the sole `Entries.by_label` catalog entry against the persisted schema, then
enumerates **every** visible key under the collection-1/index-1 prefix. Only
epoch 1 occurred. The [index key](https://github.com/sourcenetwork/defradb/blob/e152b5cab59d80c3e199a38de8231ff64cc35b2a/internal/keys/datastore_index.go)
contains collection, index, epoch, encoded label and document short ID, in that
order. The [ID mapping](https://github.com/sourcenetwork/defradb/blob/e152b5cab59d80c3e199a38de8231ff64cc35b2a/internal/keys/systemstore_doc_id.go)
`s/d/s/<short>` supplies the literal ID; `s/d/p/<literal>` must return the
exact [DocRef bytes](https://github.com/sourcenetwork/defradb/blob/e152b5cab59d80c3e199a38de8231ff64cc35b2a/internal/keys/systemstore_doc_ref.go)
for that same collection and short ID. The separate `s/d/r/<short>/<literal>`
alias key must also contain that literal ID. The final comparison uses the
logical roles from this run, not IDs copied from the expected receipt.

In negative controls on the second snapshot, swapping the expected document
roles, hiding the `other` posting, or adding the old `before` posting from the
first snapshot each failed the set comparison. Substituting the original
document's reverse DocRef for the inserted one's failed the DocRef check.
These controls changed verifier inputs in memory, not the Badger stores.

### Does changing one posting preserve its same-label sibling?

The [same logical history](../../experiments/defra_duplicate_history.py)
ran on stock [Go v1.2.0](results/defradb-duplicate-label-20261211.json)
and [Rust v0.20.0](results/defradb-rust-duplicate-label-20261211.json).
Insert the original, create nonunique `by_label`, then insert the sibling
with the *same* label. Reopen, update only the original, reopen again.
Lookups must return the exact document identities, not just a set of labels.
The separate closed-store readers must find the same logical multiset.

| Observation | Go / Badger | Rust / Regolith |
| --- | --- | --- |
| First closed store | `shared -> original`, `shared -> sibling` | Same two roles, checked independently |
| Second closed store | `after -> original`, `shared -> sibling` | Same two roles, checked independently |
| Indexed fetches: pre-index, indexed, first reopen, then both final lookups | `0,2,2,1,1` | `0,2,2,1,1` |
| Clean service shutdowns | 3, exit 0 | 3, exit 0; both offline dumps also exit 0 |
| Negative controls detected | 6, including a crossed reverse DocRef | 5, including duplicate and crossed mappings |

With the verified releases and pinned port corpus above, use **new** output
directories. The Go observer reads raw keys; the Rust observer parses
rendered Regolith lines. Do not give Rust dumps to the Go key decoder.

```sh
d="$port/ports/defradb/tests/upstream"
python3 -B experiments/defra_duplicate_label.py "$work/defradb_1.2.0_linux_x86_64" \
  "$work/badger-linux-amd64" "$d" "$work/go-duplicate" > "$work/go-duplicate.json"
python3 -B experiments/defra_rust_duplicate_label.py "$work/defra" \
  "$d" "$work/rust-duplicate" > "$work/rust-duplicate.json"
```

Both commands exited 0. The [Vive consumers](../../surface/tests/algorithms/defradb-posting-key/pairs/README.md)
then compared actual Go keys. An authored Surface caller needs only two
borrowed windows, `std.bytes.equal` and a named result carrying both IDs.
An independently written direct-Core caller provided the comparison; the
oracle rejected a length-only comparison and loss of the second ID in
two mutated callers. This removes the proposed need for a new
pair-iteration construct **for this consumer**. It does not add a public
secondary index to the Vive service, establish cross-store compatibility,
or test crash recovery or retained versions.

To check the saved row summaries without starting a database, run:

```sh
r=docs/vive/results
python3 -B experiments/defra_compare_duplicate_roles.py \
  "$r/defradb-duplicate-label-20261211.json" "$r/defradb-rust-duplicate-label-20261211.json"
```

The [comparator](../../experiments/defra_compare_duplicate_roles.py) uses
the original and sibling roles, not equal literal IDs across engines. It
requires the same corpus revision and checks each engine against the expected
six reads and two persisted multisets. Two engines making the same mistake
must still fail. Equality queries have no ordering contract; the explicit
`seq ASC` query does. This does not authenticate a receipt, reparse a dump,
recheck index fetches or attribute execution to Vive.

### Compare a stock and an installed Rust CLI

Build both CLIs from Rust `76e33a06a85d4e5108a59f2aac92070df70e51de`
using the same Cargo profile and separate targets. The [port installer](https://github.com/vive-code-lang/defradb/blob/878c07f2efde6d79c19943f4041d1a754576fda6/ports/defradb/integration.md#build-the-port)
changes policies even with its default options. `--native-core core` also
selects the [patched document-key constructors](https://github.com/vive-code-lang/defradb/blob/878c07f2efde6d79c19943f4041d1a754576fda6/ports/defradb/doc_index_key/upstream.patch).
Record the compiler revision, port changes, installer options and Cargo flags
with the results.

Run the [matched history](../../experiments/defra_matched_cli.py) on Linux
with Python 3.11 or newer. Set `port` to a local Vive DefraDB repository
containing `878c07f2`, the two CLI paths to your builds, and `out` to a
new scratch directory. Repeat for each installation profile.

```sh
python3 -B experiments/defra_matched_cli.py "$port" "$stock" "$installed" "$out"
```

The runner takes the HTTP client and posting observer from that exact Git
revision. It records executable digests, HTTP exchanges, process exits and
stopped-store dumps. Read `stock/report.json` and `installed/report.json`
under `out`. Each CLI must satisfy the independent expected creation roles,
index fetches, six reads and two posting multisets. The stock CLI dumps both
stores. The installed CLI must give the same postings and reverse keys when
dumping its store copies. The runner reports literal ID equality separately.
The [bidirectional cross-open experiment](https://github.com/vive-code-lang/defradb/blob/878c07f2efde6d79c19943f4041d1a754576fda6/ports/defradb/tests/upstream/storage_reopen.py)
opens one store with both CLIs.

**Observed on 2026-12-15, Linux x86-64.** Each installed build used a local
migration of port `878c07f2` to Vive draft 511 at
`fce7d23ac59a1011f33506531eb5b98a105d6f3a`. That migration has no separate
published port revision. Builds used Rust and Cargo 1.99.1, Clang 18,
`CARGO_INCREMENTAL=0` and
`cargo build --locked --offline --profile super-dev -p cli --bin defra --target-dir target`.

| Rust CLI | Executable SHA-256 |
| --- | --- |
| Stock | `096b2ead7b4b9cfa70b0b29ab9cb698f90f28b7ca8912164902be8a1fbb0e939` |
| Default installer | `9b18aad711bd2f8ca77a2812129093a65599dcb67015c73bf88bab9eb44efc2d` |
| `--native-core core --surface surface` | `2cabc93b095d7b832c7c162be3662c3d1e4a11c2296357db97692371af4fed08` |

All three builds matched the literal IDs, rows, postings and reverse keys.
The five equality reads fetched 0, 2, 2, 1 and 1 entries from the index.
Each run had three clean exits and rejected all five altered posting controls.

Use the [native entry witness](../../surface/tests/algorithms/storage-uvarint/document-index/README.md#observe-calls-to-the-ports-native-worker)
in a separate run to determine which operation calls the worker. Distinguish
startup, queries and dumps. This uninstrumented history covers two documents
on clean shutdown and reopen. It gives no measure of crash recovery, complete
application parity, deployment size or speed. The earlier release controls
retain their own digest checks.

### Check the saved transaction histories

For the Rust development pilot at `76e33a06` with installer `878c07f2`,
run `python3 experiments/defra_transaction_receipts.py "$receipts"` from
the Vive checkout. Point `receipts` at the directory containing
`sources.json` and `consumer/transactions-{stock,default,native}.json`
from the same run. The [offline reader](../../experiments/defra_transaction_receipts.py)
checks all eight histories per build, not the producer's summary. Exit 1
rejects missing or inconsistent observations.

A competing writer may win on one build and lose on another. Check the
observed commit replies against the recovered document, both indexes and
the second reopen for **that build**. Before a WAL write only the old
transaction is legal. After an unacknowledged full write either complete
state is legal. Acknowledged changes must survive and unrelated pending
writes must not. The injected HTTP 507 case exercises a refused write,
not a real full disk. All cases include a fresh write after recovery.

By default both readers report file digests and check declared build
identities only. With Python 3.11+, add `--sources-sha256 "$pin"` using
the digest of the exact `sources.json` bytes retained independently at
build time. Do not derive the pin from the directory under review.
Add `--binaries "$stock" "$default" "$native"` to compare all three CLI
files in installer order against that pinned inventory without running them.
`verified_binary_sha256` is null when files were not checked. A match
identifies the files, not which process produced each observation. It
does not establish power-loss durability, replication or release performance.

For the separate [interrupted recovery supplement](../../experiments/defra_recovery_receipts.py),
run `python3 -m experiments.defra_recovery_receipts "$receipts" "$supplement"`.
Use the supplement's `receipts` directory as the second argument. Keep the
two directories separate. The reader requires the same build record and
the original stock old and new observations. It checks the short write,
retry offset and remaining length, including a one-byte remainder. It
distinguishes a kill before truncation from one after truncation, and a
kill at the end of a replay read from completed recovery. Both additional
replica directions must match the stock history through reopen. This is
a comparison of saved observations, not a new process or power-loss test.

## Feature-equivalence manifest

| Area | Observable contract / fixture family | Required comparison |
| --- | --- | --- |
| Documents/schema | Types, defaults, nulls, arrays, errors, relation behavior | Exact stable outputs and errors where contractual |
| DQL/GraphQL | Queries, mutations, subscriptions, aggregates, ordering, explain, cursor behavior | Existing independent integration suites plus adversarial cases |
| Content addressing | Canonical encoding, CID/doc IDs, float parsing and bit preservation | Golden byte/ID fixtures, cross-language generation |
| CRDTs | Merge, causal history, conflict behavior, convergence | Randomized operation histories and mixed-version nodes |
| Storage/transactions | Regolith behavior, durability, rollback, scans, indexes, recovery | Crash/reopen, partial writes, low-space and large-data tests |
| Replication | libp2p, Bitswap, discovery, reconnect, encrypted transport | Go/Rust/Vive mixed-node replication and partition/heal tests |
| Authorization/identity | NAC, local Zanzibar/ACP, keys, Vera variants as selected | Deny/allow fixtures, key lifecycle and policy updates |
| Encryption/search | Searchable encryption, encrypted indexes; Rust full-text search | Equivalent feature bundle, no security reductions |
| Migrations/Lens | Wasm transformations, errors and non-destructive schema evolution | Versioned migration fixtures and failure rollback |
| APIs/embedding | CLI, HTTP, FFI header, JSON schemas, ownership and error ABI | Existing external clients and ABI stress tests |
| Additional Rust features | Optional iroh, experimental Postgres, vector/cursor/backup features as shipped | Explicitly named included/excluded feature sets, matching artifacts |
| Browser/mobile | Persistent storage, transport adapters, background/lifecycle behavior | Actual browser/device tests, not kernel-only Wasm |
| Operations | Configuration, query budgets, observability, shutdown | Load, cancellation, close-failure and recovery scenarios |

The pinned `justfile` names integration areas `basic query vector acp nac p2p encryption identity backup vera verars fts p2p_iroh cursor`. Preserve their scope. Unit tests alone cannot replace them. Its `integration-go` covers selected P2P Go tests; it is not automatically the entire Go suite. Record suite inventory, executed test IDs, skips and expected failures. A skip is not a pass.

## FFI adoption path

Begin by implementing deterministic canonical-value and CRDT kernels behind the existing C-compatible boundary. Keep allocator/free ownership, borrowed pointer validity, thread safety, callback ownership, panic/unwind policy, and error allocation explicit. Exercise boundary calls under sanitizers and malformed inputs. A wrapper may retain the existing Rust implementation for everything else, but must disclose that retained code and cannot call the result a full Vive rewrite.

Grow through query primitives, then storage/transaction ownership, then protocol/authorization modules. At each step reuse the same independently maintained fixtures; agents may not edit expected outputs to make the candidate pass. Data-format and network compatibility are hard constraints before optimization. Replaced-source inventory and foreign retained-symbol attribution make progress measurable.

## Size and performance gate

Compare at least the shipping full libp2p/Lens/Vera bundle and each selected lean or mobile bundle against the corresponding Rust bundle. The README explicitly distinguishes those capabilities. A lean artifact cannot beat a full artifact by omitting migrations or access control. Compare native CLI/library and browser/Wasm artifacts separately, and include runtimes/adapters/static dependencies and all required sidecars.

Provisional success: full contractual suite passes with no unexplained skips; at least 20% smaller complete footprint on the declared workload/target matrix; no more than 5% throughput regression and no worse p95 latency beyond an agreed noise margin at matched load; startup/memory reported independently. Calibrate the 20% hurdle against engineering cost and baseline variance before the expensive port. A 1% size difference is unlikely to justify a new language's ecosystem cost.

The [size follow-up](14-size-optimization.md) identifies Lens as a retained-code investigation, based on the pinned Wasmtime/Cranelift manifest and already shared/lazy engine. An interpreter or AOT split is an experiment, not an approved capability reduction. Test accepted new modules, host ABI, fuel and epoch/cancellation behavior, memory ceilings, concurrency limits, migration errors and rollback before selecting a replacement. External compilers and precompiled module caches count toward the bundle. No replacement engine or full-bundle measurement has run.

## Reproduction procedure and stop conditions

1. Check out exact commits into isolated benchmark directories, preserve locks, inventory features, and record toolchain/host versions.
2. Use pinned repositories' setup/doctor instructions; retain downloaded tool hashes. Build their normal optimized configurations before applying further matched tuning.
3. Inventory and execute unit, integration, FFI, Go-interoperability, migration, browser and recovery suites appropriate to each feature bundle.
4. Build the same feature bundles for the candidate, run independent fixtures, and publish all omissions, failures and skipped tests.
5. Measure complete artifacts and workloads repeatedly on declared hardware. Attribute dependency and symbol differences before claiming language-related savings.

Stop or narrow the project if retained dependencies dominate, the restricted-Rust alternative matches benefits, safety checks must be removed to win, compatibility needs a forked test oracle, or target adapters erase footprint/iteration gains. The current result is **unrun**: there is no full compiler or DefraDB port to test.
