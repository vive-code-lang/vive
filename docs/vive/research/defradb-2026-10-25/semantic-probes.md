# Five query defects reproduced against the exact Rust CI binary

Observed on 2026-10-25 at approximately 23:00 UTC. These are local executions of the **exact inspected Rust commit**, not source-only predictions or tests against a nearby release. No upstream source was changed, and no database/compiler build was performed.

A later [independent experiment](independent-controls.md) adds a sixth Float64 equality/index defect and distinguishes failing ordinary limit/offset from passing cursor controls. The five cases below retain their original scope and evidence.

## Provenance and scope

| Item | Observed value |
| --- | --- |
| Rust repository commit | `76e33a06a85d4e5108a59f2aac92070df70e51de` |
| Workflow / artifact | [CI run 40167502467](https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502467), artifact `12588654493`, `defra-ci-binaries` |
| Build | `cargo build -p cli --profile super-dev`; the workflow copies `target/super-dev/defra` into the artifact. This is a CI integration binary, **not a release-profile measurement**. |
| Binary self-report | version `0.5.0`, exact commit above, `rust: "1.98 linux/x86_64"`, Go compat `53f0e76a3`. The `1.98` is package MSRV metadata. |
| Actual compiler | Exact build-job log: `rustc 1.99.1 (58cf8f9c3 2026-10-13)`, release `1.99.1`. |
| Node configuration | Memory store; `--no-p2p --no-keyring --workers 1`; loopback-only HTTP at `127.0.0.1:19112` / `19113` / `19114`; isolated task-owned root directories. The ACP case additionally uses `--document-acp-type local`. |
| Lifecycle | Each Python driver starts its own subprocess, runs requests, sends terminate, waits, and kills only that subprocess if needed. All successful runs exited `0`; no node remains running. |
| Comparator scope | Same node and data before/after index creation; independent integer ordering; 11-field/12-field control. No Go executable was run. |
| Performance scope | None. The probes establish behavior, not throughput or latency. |

The binary reported its exact Git commit via `defra version --format json`; the preserved output is `semantic-probes/version.json`. Its `rust: "1.98 ..."` string comes from package `rust-version` metadata, not an observed `rustc --version`, and is not used to identify the actual compiler. Workflow source identifies the profile at [ci.yml:192–203](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/ci.yml#L192-L203). The artifact ZIP is approximately 90.6 MB compressed and contains `defra` and `defra-iroh`; only `defra` was extracted. Neither executable nor ZIP is copied into the research reservation.

Actual compiler provenance comes from [build job 121091475543](https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502467/job/121091475543), which printed `rustc +stable --version --verbose` at 06:00:17 UTC. The binary's version field uses `env!("CARGO_PKG_RUST_VERSION")` at [defra-version/src/lib.rs:60–65](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-version/src/lib.rs#L60-L65).

Successful probes use raw HTTP POST `/api/v0/graphql` with `Content-Type: application/json`, retaining the complete status and body. Schema/index creation uses the same binary's CLI against that loopback node. CLI `--url` expects a socket address without `http://`; the HTTP client uses the URL scheme.

Two preliminary setup attempts are excluded from all findings: one omitted `--no-keyring` and returned the expected missing-secret error; another used `http://` in the CLI socket-address argument and schema creation failed. The latter's subsequent missing-schema GraphQL errors are not query-defect evidence. The valid drivers stop if schema creation fails.

## 1. An accepted 12-field composite index causes a request panic

Create an indexed type with twelve integer fields:

```graphql
type Wide @index(fields: ["f0","f1","f2","f3","f4","f5","f6","f7","f8","f9","f10","f11"]) {
  f0:Int f1:Int f2:Int f3:Int f4:Int f5:Int
  f6:Int f7:Int f8:Int f9:Int f10:Int f11:Int
}
```

Insert one document with all fields zero. Filtering the first eleven fields with `_eq:0` succeeds and returns `{"data":{"Wide":[{"f0":0}]}}`. Adding the twelfth equality yields HTTP **500**:

```json
{"error":"the request failed on an internal error; see the node's log"}
```

The node log names the exact operation:

```text
panicked at crates/query/src/planner/index_selection/conditions.rs:399:22:
attempt to subtract with overflow
```

The planner computes `score += 10 - i as u32` for each covered field. The twelfth field has `i == 11`. The schema is accepted and data writes succeed, so this is not an invalid-input rejection. [Scoring implementation:386–407](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L386-L407).

The worker catches the panic. A normal query immediately afterward returns HTTP 200 with both stored `Num` documents. This is a failed request with node survival, **not a process crash**. The exact 11/12-field requests, replies and follow-up are in `results-valid.json`; the relevant diagnostic is in `diagnostic-evidence.json`, with the full log retained in the research workdir.

**Correction direction:** use a scoring formula defined for every accepted index width, such as nonnegative saturated positional preference plus separate coverage strength. Do not reject a valid wide index merely to hide the arithmetic defect. Add one behavioral test spanning the threshold and preserve error isolation.

**Vive implication:** checked arithmetic exposes bugs but does not by itself deliver a usable error contract. Cost/score arithmetic needs a domain that admits the algorithm's actual inputs; panic isolation and explicit error propagation remain runtime/FFI obligations.

## 2. Adding an index changes `_all` results for an empty array

Create unindexed `type Arr { name: String scores: [Int] }`, then insert:

```json
{"name":"empty","scores":[]}
{"name":"high","scores":[101]}
{"name":"low","scores":[1]}
```

Run the same request before and after `defra ... client index new --collection Arr --fields scores`:

```graphql
{ Arr(filter: {scores: {_all: {_gt:100}}}) { name scores } }
```

| State | Data returned | Executed-index evidence |
| --- | --- | --- |
| Before index | `empty:[]`, `high:[101]` | Explain: `indexFetches:0`, `filterMatches:2` |
| After index | `high:[101]` only | Explain: `indexFetches:1`, `filterMatches:1` |
| After delay and repeat | `high:[101]` only | Same wrong membership |
| Unfiltered after index | All three original rows | The missing empty row still exists |

This also reproduces with two otherwise equivalent types, one indexed and one unindexed. The current evaluator explicitly returns true for `_all` on an empty array; this is not a test author's invented expectation. [Evaluator:223–242](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L223-L242).

**Correction direction:** an index used to produce candidates must retain every row that can satisfy the residual predicate. Include the empty-array sentinel in eligible candidates or decline that optimization and scan. Rechecking the predicate after an incomplete candidate scan cannot recover rows already omitted.

**Vive implication:** refinement types and optimizer proof obligations should distinguish an exact index predicate from a candidate superset. The general requirement is semantic preservation under optimization; `_all` itself belongs in the database library, not in language syntax.

## 3. Typed integer ordering loses the unit above `2^53`

Create `type Num { value: Int tag: String }` and insert `9007199254740992` and `9007199254740993`, with each exact decimal value also stored as a string tag. The insert responses and later unfiltered query preserve both integers exactly.

```graphql
{ Num(filter: {value: {_gt:9007199254740992}}) { value tag } }
```

The result is empty, both before and after creating an index on `value`. With the index, explain reports one document fetched through the index, then zero filter matches. The exact equality query for `9007199254740993` returns its one correct row.

The ordered comparator converts both JSON numbers to `f64`, collapsing these adjacent integers. Equality has an exact i64/i64 branch, which explains the apparently inconsistent result. [Equality and ordering code:15–20,76–84](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L15-L84).

**Correction direction:** compare integer/integer values exactly; implement an explicit and specified mixed numeric comparison policy instead of unconditional floating conversion. Preserve the schema numeric domain throughout the planner/evaluator boundary.

**Vive implication:** a semantic integer must not silently become approximate because the runtime value container uses a common numeric accessor. Closed value variants and schema-directed operators are more important than merely choosing a smaller machine width. This probe is an integer invariant and an internal Rust behavioral observation; it is not a newly executed Go-vs-Rust parity test.

## 4. Timestamp-shaped `String` equality changes after indexing

Create `type Txt { value: String }`; store `"2024-01-01T00:00:00Z"`. Query a different string representing the same timestamp:

```graphql
{ Txt(filter: {value: {_eq:"2023-12-31T19:00:00-05:00"}}) { value } }
```

| State | Result |
| --- | --- |
| Before index | Returns the stored UTC string |
| After index on `value` | Empty result |
| Delayed repeat | Empty result |
| Exact original text after index | Returns the stored value; explain confirms `indexFetches:1` |
| Unfiltered after index | Returns the stored value |

This is an index-invariance violation regardless of which of the two comparison policies the product ultimately chooses. It is not just incomplete index backfill: the exact-text indexed lookup succeeds, and the delayed alternative lookup still fails.

The evaluator attempts datetime equality for any unequal pair of strings. Index normalization, correctly considering the field type, only treats declared `DateTime` values as times and preserves declared `String` values as strings. [Evaluator:25–33](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L25-L33), [index normalization:118–145](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/values.rs#L118-L145).

**Correction direction:** select comparison and canonicalization by declared schema type and make evaluator equality congruent with index-key equality. Do not infer semantic type by trying parsers on the contents of an untyped string.

**Vive implication:** semantic domains should remain explicit across generic containers, codecs and FFI. A `String` and a `DateTime` may share a transport representation but should not share an accidental runtime equality implementation.

## 5. An ordering index applies a limit before access filtering

The ACP probe uses the repository's local policy shape from `tools/integration-test/tests/acp/index.rs`: one anonymous/public document and one owner-only document. It generates a fresh secp256k1 identity in memory at each run; no private key, JWT, signature or Authorization header is preserved in the driver, logs or result records. The output labels the principal only as `owner`.

Create a policy-protected `Users` collection with `name:String` and `age:Int`. Insert `Zpublic` anonymously, and `Aprivate` under the generated owner identity. The names deliberately order the inaccessible row first.

```graphql
{ Users(order:{name:ASC},limit:1) { name age } }
```

| Query / state | Observed result |
| --- | --- |
| Anonymous, before name index | `Zpublic` |
| Anonymous, after name index | Empty list |
| Anonymous, after index, no limit | `Zpublic` |
| Owner, after index, limit 1 | `Aprivate` |
| Anonymous limited query repeated after delay | Empty list |

The limited query's explain reports a `limitNode` above a `permissionFilterNode`, with only one document fetched through the index. The first index row is denied, and the scan has already stopped before reaching the public row. No unauthorized row was returned in this test; the observed defect is incorrect result truncation.

The planner's order-only path passes query limit and offset into the index scan; access filtering is installed above that scan. [Order-only selection:109–115](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/index_methods.rs#L109-L115), [scan parameters:181–195](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/index_methods.rs#L181-L195), [access-filter installation:739](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/mod.rs#L739).

**Correction direction:** let the limit count rows that pass every downstream membership-changing operation. Either avoid pushing the fetch bound below ACP/application predicates, or integrate their outcomes into a refill mechanism. Merely keeping an outer `LimitNode` does not repair a prematurely exhausted inner scan.

**Vive implication:** effects/permissions are not annotations that may be reordered freely. Optimizer IR needs a way to express predicates and cardinality changes, and transformations must preserve their ordering obligations. The implementation can use ordinary typed plan nodes; the database case does not require a new language keyword.

## Reproducing and reading the evidence

The ignored local executable is `/root/code/vive-code-lang/.research-cache/semantic-probes/defra`. Obtain the same named CI artifact if reproducing elsewhere and confirm its `version --format json` commit. Copy the three drivers to a fresh scratch directory before rerunning: they write results and logs beside themselves, so running the archived originals would overwrite the archived observations. Check that ports 19112, 19113 and 19114 are unused before launch; these drivers use fixed loopback ports and must not target another running database. From that scratch directory, run:

```bash
DEFRA_PROBE_BINARY=/path/to/exact/defra python3 probe.py
DEFRA_PROBE_BINARY=/path/to/exact/defra python3 before_after.py
DEFRA_PROBE_BINARY=/path/to/exact/defra python3 acp_limit.py
```

The first driver covers the 11/12-field threshold, scalar controls, indexed/unindexed collections and post-panic node survival. The second runs before/after-index comparisons on the **same collection and stored documents**, adds explain and exact-match controls, and repeats queries after a delay. The third adds owner/anonymous ACP controls on the same collection before and after index creation. All write raw results beside the driver and terminate their own node.

Preserved small artifacts:

- `semantic-probes/version.json`: binary's version/commit report.
- `semantic-probes/artifact.json`: exact workflow/artifact/build provenance and local retrieval path.
- `semantic-probes/probe.py`, `before_after.py`, `acp_limit.py`: complete drivers with schema, data, queries and lifecycle.
- `semantic-probes/results-valid.json`, `results-before-after.json`, `results-acp-limit.json`: raw status/body records; setup mutations are included.
- `semantic-probes/diagnostic-evidence.json`: exact panic/catch diagnostic lines and the retained full-log location.

Full runtime logs remain outside Git under `/root/code/jeffniu-codex-workdir/work/2026-10-25/defralens-vive-defradb-design/semantic-probes`. The committed package retains structured observations and reproduction drivers, following the repository's policy to exclude runtime logs.

No expected result was edited to create a passing check. These scripts record observations rather than replacing the maintained upstream regression corpus. No upstream issue or PR was posted, and no source correction was applied.

## Interpretation for the language study

The useful result is not “Rust cannot implement a correct database.” Each defect is repairable in Rust. The lesson is that a safe language's guarantees stop well before query semantics: optimizer candidate completeness, equality/key congruence, numeric-domain preservation and arithmetic-domain validity need explicit architecture and independent tests.

Vive should use these cases as acceptance workloads for its plan IR, typed values, FFI manifests and error model. A port that reproduces every baseline output would faithfully preserve these bugs; a port that silently changes them could break an intended compatibility contract. Keep the frozen compatibility lane, specify approved semantic corrections, and test corrected behavior independently.
