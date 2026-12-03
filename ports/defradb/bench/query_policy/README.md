# Compare DefraDB limit and cursor policies

Use the **node workload** to measure the cost of each policy in DefraDB’s asynchronous query loop. Use the **public database workload** to find out how much of that cost is visible to a client reading stored documents over HTTP. Both workloads check the returned documents and cursor metadata before collecting timings.

| Question | Start here |
| --- | --- |
| What does a call to checked native C cost relative to generated Rust and the original Rust node? | [Build the three arms](#harness-and-execution-stages), then run the [node](#node-workload) or [HTTP](#public-database-workload) workload. |
| Does exposing the C policy to the Rust linker change the result? | The [five-arm node report](link-results/README.md) and [stored-query report](stored-link-results/README.md) describe completed cohorts. The [five-arm HTTP driver](#five-arm-stored-query-entrypoint) needs separately built products. |
| Why do the public limit queries sort an unindexed field? | The [indexed-window regression](../../fixes/indexed_window/README.md) explains two defects in the pinned Rust baseline. |

## Source controls

The three-arm protocol pins Rust DefraDB to `76e33a06a85d4e5108a59f2aac92070df70e51de` and the Vive policy and runtime to `c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3`. Record the runner revision separately. The [materializer](prepare.py) starts every arm from the same Rust archive and copies the same [node fixture](node.rs) into each one.

| Arm | Policy called by the query loop |
| --- | --- |
| `original` | The original Rust `LimitNode` and `CursorNode`. |
| `scalar` | The integrated loops with Vive decisions compiled to scalar Rust. |
| `native` | The integrated loops call checked C exports for the limit and backward-next decisions, with scalar fallback. The backward-row, backward-finish and forward decisions use the same scalar Rust as the `scalar` arm. |

Use `prepare.py` for this comparison. The general [port installer](../../port.py) changes additional query and storage operations. Record the compile and link commands, generated sources and native archive. Observe actual native calls in a separate diagnostic run if you intend to attribute a difference to the call boundary.

## Harness and execution stages

Run the shell blocks from the Vive repository root on Linux. Use Python 3.12, Lean 4.19.0, Clang 18.1.3, `ar`, `taskset` and a Rustup `stable` toolchain reporting Rust 1.99.1. The [builder](run.py) checks the Rust version and builds with Cargo’s locked, offline release profile. Populate the Cargo cache for the pinned DefraDB lockfile and install the upstream native build dependencies first. Use `--cargo-home PATH` on both build stages if the cache lives outside the default location.

Set `defradb_rs` to the absolute path of a Rust DefraDB repository containing the pinned commit. The Vive checkout also needs the pinned Git object. These commands extract the inputs into a fresh scratch directory and build the exporters from the frozen Core source. Keep the same shell for the later stages.

```sh
d=ports/defradb/bench/query_policy
work=$(mktemp -d)
rust_pin=76e33a06a85d4e5108a59f2aac92070df70e51de
vive_pin=c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3
git rev-parse HEAD > "$work/runner-revision"
git -C "$defradb_rs" archive "$rust_pin" > "$work/rust.tar"
git archive "$vive_pin" core ports/defradb > "$work/vive.tar"
mkdir "$work/exporters"
tar -xf "$work/vive.tar" -C "$work/exporters"
(cd "$work/exporters/core" && lake build nativeC nativeRust)
bin="$work/exporters/core/.lake/build/bin"

python3 "$d/prepare.py" "$work/arms" --rust-archive "$work/rust.tar" \
  --vive-archive "$work/vive.tar" --native-c "$bin/nativeC" \
  --native-rust "$bin/nativeRust" --cc clang-18
products="$work/products"
python3 "$d/run.py" build --work "$work/arms" --output "$products" --cc clang-18
binaries="$products/binaries.json"
```

Inspect `$work/arms/materialized.json` for source differences, exporter paths, native archive members and the C flags (`-std=c11 -O2 -fPIC -pthread`). Each arm has an independent Cargo target. The builder saves the `node`, `trace`, `audit` and `defra` executables for each arm in `binaries.json`. A node-only build can omit the CLI with `--skip-cli`. Before using `--resume`, inspect the prior command receipts and saved products. It reuses successful build commands with matching arguments, directory and recorded environment. The timing and observer products use the same Cargo target, so verify you selected the intended product after a resumed build.

## Node workload

Each node pulls from a fixture with a unique ID, numeric rank and 64-byte payload per document. Fixture creation is outside the clock. The **fresh** interval starts with construction of the child source and query node, followed by initialization and start. The **initialized** interval begins after those steps, with the first pull. Both include consumption through EOF, the result digest, page information, close and destruction. Thus the backward cursor fills its buffer inside both intervals. The runner prepares initialized nodes in batches of up to 1,024. [Lifecycle and clocks](node.rs)

| Case | Eligible child rows | Limit | Offset or boundary |
| --- | ---: | ---: | --- |
| Empty limit | 0 | none | offset 0 |
| Immediate stop | 4,096 | 0 | offset 0 |
| Single row | 1 | 1 | offset 0 |
| Offset page | 4,096 | 64 | offset 2,048 |
| Exhausted offset | 4,096 | 64 | offset 4,097 |
| Full stream | 65,536 | none | offset 0 |
| Empty indexed backward | 0 | 64 | before rank 0 in a one-row fixture |
| Single indexed backward | 1 | 1 | before rank 1 in a two-row fixture |
| Indexed backward page | 4,096 | 64 | before rank 4,096 in a 4,097-row fixture |
| Buffered backward page | 4,096 | 64 | no boundary |
| Buffered backward boundary | 4,096 | 64 | before the document at rank 2,048 |
| Long buffered backward | 65,536 | 64 | no boundary |

For an indexed page the child accepts an exclusive seek, yields eligible rows in descending rank order, and the node reverses the collected page. The fixture encodes seek keys from rank bytes. In the buffered case the boundary matches the actual document ID. Rank identifies which document supplies the boundary. Validate child polling separately because `exec_info.iterations` counts public calls.

Set `node_cpu` to an available CPU number. The trace check compares rows, payloads, cursor fields, page flags and polls with independent expectations for all 24 case/phase combinations. Run the materialized `vive_limit` and `vive_cursor` differential suites for errors, cancellation, retained state, overflow and the two backward algorithms. Keep the observers in separate products. [Trace checker](check.py)

```sh
for arm in original scalar native
do
  python3 "$d/check.py" --binary "$products/$arm/trace" --out "$work/trace-$arm" || exit 1
done
python3 "$d/run.py" pilot --binaries "$binaries" --cpu "$node_cpu" --output "$work/pilot"
reps="$work/pilot/repetitions.json"
python3 "$d/run.py" measure --binaries "$binaries" --cpu "$node_cpu" \
  --repetitions "$reps" --output "$work/node"
python3 "$d/run.py" audit --binaries "$binaries" --cpu "$node_cpu" \
  --repetitions "$reps" --output "$work/allocations"
```

The excluded pilot uses the original arm to choose a common repetition count per case and phase. A complete node run writes `$work/node/complete.json` with 576 groups and 1,728 samples. The separate allocation run counts Rust global allocator calls, bytes and releases. Those counters cover requests to that allocator. Live storage and allocations handled independently by C are outside their scope.

## Public database workload

The [HTTP runner](public.py) creates four collections with 0, 1, 4,096 and 4,097 documents in a Regolith store. Six ordinary queries order by the unindexed, zero-padded `payload`. Their full scan and sort avoid two defects in the pinned rank-indexed path, where `limit:0` returns one row and the offset can be applied twice. GraphQL defines zero as unlimited, while a direct `LimitNode(Some(0))` stops before its first poll. The [correction](../../fixes/indexed_window/README.md) is tested on its own source tree.

The six cursor queries order by the indexed `rank`. Matched queries before rank 4,096 use either a typed order-key token or a legacy document-ID token. The keyed token permits a seek. The legacy token and the no-token queries use buffering, even if the child reads an index. A [constructor diagnostic](seek.py) checks all 18 arm/cursor decisions. The diagnostic build reuses the ordinary Cargo targets, so finish saving the ordinary products before starting it.

Set `server_cpus` to a CPU list accepted by `taskset` and `client_cpu` to a separate CPU number. Validation obtains cursor tokens and explain plans on untimed copies. The diagnostics must refer to the same normal binary paths used for validation and timing.

```sh
http="$work/http"
diag="$work/diagnostics"
public_run() {
  stage=$1
  shift
  python3 "$d/public.py" "$stage" "$http" --original "$products/original/defra" \
    --scalar "$products/scalar/defra" --native "$products/native/defra" "$@"
}
public_run prepare
public_run validate
python3 "$d/seek.py" prepare --work "$work/arms" --binaries "$binaries" --output "$diag"
python3 "$d/seek.py" build --cc clang-18 --output "$diag"
python3 "$d/seek.py" collect --output "$diag" --public-work "$http"
public_run measure --seek-proof "$diag/seek-proof.json" --build-provenance "$binaries" \
  --server-cpus "$server_cpus" --client-cpu "$client_cpu"
```

Each of the 864 servers starts on its own copy of the closed fixture. A TCP connection checks readiness. The first timed query includes connecting, sending the request, reading the response and decoding JSON. Three untimed warmups precede the timed batch of 64 requests on the reusable connection. Each request constructs a new query plan. Store copying, startup, response comparison and shutdown are outside the intervals. The OS file cache can remain warm across servers. The driver records CPU masks, client wall time, server CPU ticks and the `RUST_LOG=error` override in its protocol and receipts. Earlier cohorts retain their original logging conditions.

## Collection and reporting

For each workload and phase, the three-arm plan contains 24 blocks, each of the six arm orders occurring four times. Run the [analyzer](analysis.py) with either input or both. Keep the public `cases.json` beside the `measured/` directory because the analyzer reads it from the parent directory.

```sh
python3 "$d/analysis.py" --node "$work/node" --public "$http/measured" --output "$work/report"
```

Read `report.md` for the median and inclusive quartiles of the within-block cost ratios for scalar/original, native/scalar and native/original. The denominator is the cost per completed operation in the same block. A ratio below one favors the numerator. Inspect `report.json` for `complete`, `all_ratios_resolved` and per-sample issues. A zero server CPU tick count can leave a ratio unresolved even after complete collection. Keep raw attempts, failures and timeouts with the plan. Report node wall time, node process CPU, HTTP client wall time and server CPU separately for each boundary.

## Five-arm stored-query entrypoint

The [five-arm driver](public_link.py) uses the same public fixture, queries and timing boundaries. It consumes independently built executables. The [original build report](link-results/README.md#what-ran) identifies the policy and runtime revision, compiler flags and frontend provenance limits. The [HTTP report](stored-link-results/README.md) links the corresponding absolute and paired results. The three-arm builder and analyzer above use a different set of arms and block count.

Set `manifest` to a JSON file containing absolute paths to the fixture creator, five release binaries and their build receipts.

```json
{
  "fixture_creator": "/path/to/pinned/defra",
  "binaries": {
    "scalar": "/path/to/scalar/defra",
    "ordinary": "/path/to/ordinary/defra",
    "plugin-scalar": "/path/to/plugin-scalar/defra",
    "plugin-native": "/path/to/plugin-native/defra",
    "plugin-bitcode": "/path/to/plugin-bitcode/defra"
  },
  "build_provenance": "/path/to/build-receipts.json"
}
```

Set `link_diag` to the directory with diagnostic builds made with each arm’s actual compile and link flags. Its `prepared.json` identifies each `arms[ARM].timing_binary`, and `diagnostic-binaries.json` identifies each `arms[ARM].path`. The `seek` stage collects the 30 constructor observations from those executables.

```sh
five="$work/five"
python3 "$d/public_link.py" prepare "$five" --manifest "$manifest"
python3 "$d/public_link.py" validate "$five" --manifest "$manifest"
python3 "$d/public_link.py" seek "$five" --manifest "$manifest" --diagnostics "$link_diag"
python3 "$d/public_link.py" plan "$five" --manifest "$manifest"
python3 "$d/public_link.py" measure "$five" --manifest "$manifest" \
  --seek-proof "$link_diag/seek-proof.json" --server-cpus "$server_cpus" --client-cpu "$client_cpu"
```

`planned.json` contains three balanced ten-order cycles, giving 30 blocks per case. After successful execution, `complete.json` records 360 groups, 1,800 servers and the paths to the executed plan and protocol. UTC and monotonic observations are adjacent readings from separate clocks. Use the recorded performance-counter intervals for elapsed time.
