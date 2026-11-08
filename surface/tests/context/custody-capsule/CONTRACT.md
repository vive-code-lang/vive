# Bounded historical inspection capsules

This is the selected **private implementation contract**, frozen before its
codec and independent tests. No public command, reply, basis or writer
precondition is selected. The completed owned inspection remains responsible
for ordinary Source checking, approved tool/runtime selection, full worker
admission and final provider/Source checks. Serialization cannot perform or
authenticate those steps.

## Owned data and observation time

The input is `InspectionEvidence` from the completed private join. Retain its
complete ordered Source/provider byte associations and Git IDs, entire typed
provider interface, complete nine-field observation and exact admitted worker
stdout. UTF-8 strings must encode back to the original bytes, preserving CRLF
and Unicode. The interface must re-encode to its complete canonical owned bytes.
The first Source row is the canonical root recorded by `Graph.read`; the first
provider row is the canonical entry required by `decode_snapshot`. Derive these
entries from those owned rows, never from W or a fresh path resolution.
No new Git work, live source reads, query, checker, callback or executable
selection occurs inside this codec or historical lookup.
Frozen field-equivalent carriers are also accepted as data: immutable object
tuples, observation JSON bytes and worker stdout bytes. Class names and identity
grant no approval; this permits pure historical tooling without compiler imports.

The observation instant is the existing final provider/Source check. Storage
does not extend freshness through publication. An earlier failure keeps its
original cause and produces no successful capsule. Later source changes do not
alter an old observation. Data classes, references and self-consistent records
are data, never proof of execution, producer approval or permission to edit.

## Records, scopes and limits

Use a separately selected task-owned store namespace and these internal schemas:

```text
R = {
  schema: "custody-owned-capsule/0", scope: TOKEN,
  objects: {
    source: [[logical, canonical, exact_utf8_text, git_id], ...],
    provider: [[canonical, exact_utf8_text, git_id], ...],
    interface: [complete_typed_interface, git_id]
  },
  observation: COMPLETE_NINE_FIELD_OBSERVATION,
  original_wire: {algorithm: "sha256", digest: HEX64, bytes: INT},
  presenter: {schema: "custody-owned-focused/0", source_identity: SELECTED_ID}
}
F = {
  schema: "custody-owned-focused/0", status: "observation-only",
  core_admission: "not-run", public_basis: false,
  facts: CUSTODY_FACTS_LOCAL_0,
  capsule: {
    schema: "custody-owned-capsule/0", scope: TOKEN,
    algorithm: "sha256", digest: HEX64, bytes: INT
  }
}
```

Every shown record has exactly its listed keys. `TOKEN` is 1–64 ASCII letters,
digits, periods, underscores or hyphens; it is not a path or capability. The
trusted task owner binds it to the store. Lookup requires caller, reference and
record scopes to match. References cannot locate a directory or installation.
Promise no eviction within the active scope. Closing a store handle does not
retire that scope; explicit task retirement ends the availability promise.
There is no registry, TTL service, automatic repair or permanence guarantee.

The full original worker wire is a mandatory exact companion, stored once.
SHA256/count references identify encoded bytes under the trusted store-owner
assumption; they are distinct from observed Git IDs and edit revisions. A
self-consistent record written by that owner does not authenticate execution.
Retain syntactically valid already-observed Git IDs and match them to W's ordered
rows and byte counts. Do not recompute Git hashes here. An offered same-length
comment change with an unchanged offered ID is not an execution-authentication
test; the trusted earlier observation establishes the original byte/ID binding.
`presenter.source_identity` is a nonempty UTF-8 label for the caller-selected
formatter edition, separate from the ordinary edit revision.

| Component | Limit; frames include final LF |
| --- | ---: |
| Exact worker wire | 16,384 |
| Complete capsule R | 32,768 |
| Complete focus F | 16,384 |
| Store aggregate, decoded | 1,048,576 |
| Committed objects | 128 |

Use existing bounded integer-JSON framing and fact formatting. Require the
compact `custody-facts-local/0` tag and typed-equal complete roundtrip to W's
facts. An expanded fallback, larger interface/context, malformed value or limit
overflow yields explicit presentation unavailability. Never trim fields,
substitute interface hashes, evict old references or silently increase a cap.
Valid Source or worker observations remain valid when presentation cannot fit.
R and F use canonical integer JSON with one terminal LF. W retains its exact
admitted framing and bytes; equivalent internal JSON whitespace need not be
canonicalized. Exact whole-focus success at its nominal ceiling may be
unreachable under the smaller full-W budget after dependency overhead. Keep
framing-boundary controls distinct from any valid complete-observation claim.

## Private operations

- `prepare(evidence, *, scope, presenter)` produces frozen
  `Prepared(focus, capsule, wire)` with a fresh scoped `reference` value.
- `publish(prepared, store, *, scope)` returns focus bytes only after exact
  staged readback of both objects, atomic commit and exact committed retrieval.
  Own and revalidate prepared bytes before invoking the trusted storage adapter.
  Enforce the store limits above even for a compatible in-memory adapter.
- `lookup(reference, store, *, scope)` returns frozen
  `Retained(capsule, wire)`; its `value` property returns a fresh decoded record.
  Both complete objects and their associations must validate first.

Closed shape, canonical framing, complete expected header, producer/request,
ordered Source/provider/interface associations, effective profiles, selected
function, Unicode codepoint body offsets, legacy body and worker fact/source
locations must agree. Preserve the complete legacy context from the same earlier
Checked observation; do not reconstruct or recheck its meaning in the codec.
Compare typed values: `true` cannot match integer `1`. Reuse
the existing pure fact/source-association checks where appropriate. Do not use
W's own dependency value as an independently approved expected baseline. These
checks establish internal byte/data consistency, not fresh source execution.

Require the legacy reply's twelve existing keys: `entry`, `revision`, `body`,
`profile`, `experiment`, `revision_scope`, `provider_revision`, `core_admission`,
`boundaries`, `validation`, `context_status` and `context`. Preserve additional
keys. Its known success markers remain `surface-check-passed`,
`checked-signatures` and `not-run`; its entry/body match the selected function
and root slice. The context retains `module`, `entry`, `domains`, `sums`,
`resources`, `functions`, `callers`, `omitted_functions` and `boundaries`, with
their existing string/map/list/nonnegative-integer shapes. Its selected function
retains `parameters`, `result`, `public` and matching `body`; preserve additional
fields. This is retained-data shape and association, not another semantic checker.

Independently select the current normal graph policy: 32 modules, 262,144 total
Source bytes, depth 16 and 65,536 bytes per file. These are frozen contract data,
not values selected from W or dynamically imported compiler defaults. A different
policy requires explicit contract review; refusal to present it is not a language
rejection. Derive the remaining dependency fields from the complete owned rows,
request, producer and profile metadata, then compare the full typed dependency
value. Keep this consistency check distinct from the earlier live admission.

Reuse the unchanged raw FileStore two-object transaction. New protocol code
interprets R; v0 `prepare`, `publish` and `lookup` must not relabel it as an old
receipt. The disk-backed pilot requires `durability_confirmed is True` and
`durability_status == "published-fsync-confirmed-on-this-host"` before success.
A post-replace fsync failure can leave published bytes: suppress successful
focus/reference, preserve the original cause and uncertainty, and never claim
rollback or automatically delete them. This is host-confirmed sync, not a
general power-loss guarantee. Reopened historical lookup needs no new sync.
Every publication adapter must report those exact durability attributes; do not
infer sync from its class name. Pure in-memory preparation/retrieval is useful
separately. A simulated adapter reporting sync tests orchestration, not real disk
durability.

Use `CapsuleUnavailable(ValueError)` with `phase` and `reason` attributes. Phases
are `precondition`, `format`, `store` and `lookup`. Reasons are `scope`, `record`,
`association`, `budget`, `format`, `store-write`, `store-readback`, `store-commit`,
`durability-unconfirmed`, `lookup-missing` and `lookup-mismatch`. Malformed input
shape uses `record`; internally inconsistent typed values use `association`;
bounded framing/value overflow uses `budget`; compact tag/roundtrip failure uses
`format`. Preparation failures use `precondition`, except capsule/focus size or
formatting failures, which use `format`. Lookup preserves its `lookup` phase;
malformed references use `record`, cross-scope values use `scope`, absent objects
use `lookup-missing`, and changed digest/count/companions use `lookup-mismatch`.
Store stage/readback/commit failures use their named reasons in phase `store`;
missing or false sync status uses `durability-unconfirmed`. Wrap failed committed
retrieval as `store-readback`. Preserve underlying causes; incidental exceptions
are test failures, not accepted protocol refusals. Upstream inspection errors
remain outside this codec and retain their original types and causes.
Advertised store limits above the selected caps or with incorrect types use
`store-write`. Coherently referenced noncanonical or wrong-kind R uses `record`;
coherent byte references with inconsistent reconstructed dependencies use
`association`. None of these checks recomputes the earlier Git observations.

Missing, corrupt, noncanonical, cross-scope, wrong-kind or mismatched companions
fail without live fallback. Lookup never grants `--expect`, currentness or a
new installation choice. Existing v0 behavior remains unchanged. Before public
exposure, review both specs for syntax, reply/error caps, store discovery and
retirement, installation selection and inline body/context policy. Charge all
storage, retrieval, refusal and repair costs in the later whole-agent gate.

## Independent behavior gate

The nine frozen groups in [CASES.json](CASES.json) cover complete reconstruction,
offered-data authority limits, upstream failure priority, exact boundaries,
format refusal, storage failures, corrupted retrieval, history/lifetime and v0
separation. They are not executed evidence. Implementation and test authors must
work independently; retain first failures and keep real storage/producer runs
distinct from simulated component controls.
