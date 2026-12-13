# Checked host declaration identity

Surface needs an explicit Core fact to distinguish a borrowed host schema from
an ordinary nominal record. `host Flat value:word` and `record Plain value:word`
can have identical projected fields. An empty or unused host need not occur in
any procedure signature. Field shape and reference scanning therefore cannot
serve as the authority for a new Source host input.

The small [projection change](../../core/Vive/Core/Declarations/Projection.lean)
at `9ef5f6d47` emits optional **`hostView: true`** directly from checked
`Record.isHostView`. Ordinary records, resources and opaque host-owned records
omit it. Existing fields, declaration order, privacy and `constructible` facts
stay unchanged. Missing metadata from an older tool is unknown; it cannot grant
new host admission. Neither the marker nor `constructible: true` permits Source
construction, packing, field access or host execution.

## Independent query controls

The [authored facts](../../surface/tests/interfaces/host-kinds.json) and
[original fixtures](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/declarations/host-kinds/definitions.vive) include
empty and scalar-only unused hosts, a shape-identical ordinary record, a private
ordinary record, a resource and an opaque host-owned record. A second module
imports these declarations without using their host types.

| Phase | Revision | Actual observations |
| --- | --- | --- |
| [Baseline](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-kinds/baseline.json.gz) | `5dc082b6d` | Twelve checked public/within/snapshot queries and two existing private-host refusals |
| [Candidate](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-kinds/candidate.json.gz) | `9ef5f6d47` | The same fourteen queries; removing only the positive marker reproduces every baseline reply |
| [Public Surface queries](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-kinds/surface-cli.json.gz) | `9ef5f6d47` | Six compiled/interpreted `core-api` queries preserve the marker, complete selected schema and unrelated-type exclusion |

Both query engines agree. Existing `private host` syntax remains rejected; no
private host profile is invented. Private ordinary and resource fields remain
hidden externally and available only under existing declaring-module rules.
The [receipt index](results/host-kinds/summary.json) records exact pins and limits.

Three pre-patch failures are preserved: an invalid private-host fixture, an
incorrect authored public-resource visibility expectation, and a stale direct
interpreted serializer. The [explicit corrections](../../surface/tests/interfaces/host-kind-corrections.json)
change the controls/setup without weakening Core syntax or visibility. Direct
replays now refresh both `declarations` and `Vive.Core.Declarations`; normal
Surface queries already refreshed the appropriate dependency. The failed runs
are not complete baseline evidence.

Seven receipt groups pass ordinary and optimized Python. They reject erased or
non-Boolean markers, ordinary-record promotion, visibility widening, incomplete
queries, wrong paths, relabelled tool/source revisions and malformed arguments.
The existing declaration benchmark also passes. The full Surface suite passed
1,202 tests before the final validator regression. Receipt validation checks
internal consistency, not execution attestation of arbitrary supplied reports.

## Compatibility and the next connector

Paired draft.83/contract94 documents this optional VC-012 metadata addition.
No checker, storage, native ABI or target runtime behavior changes. Existing
native host receipts retain their original source/tool pins; they are not
relabeled as new executions. At this metadata checkpoint, Source host syntax
was unimplemented. Its subsequent
[bounded connector qualification](../../surface/tests/host-ordering/README.md)
now records runtime, editor/provider freshness, target preservation and mutation
controls separately. The larger ordering algorithm/cost gate remains open under
[#74](https://github.com/vive-code-lang/vive/issues/74).

The [bounded Source proposal](../../surface/tests/host-ordering/source-plan.json)
requires this exact checked marker on root and transitive host records, with
complete public schemas and retained provider provenance. It keeps whole
synchronous roots, selected result guards and unsupported escape/target cases
explicit. Its authored cases precede compiler admission; they are not passing
Source programs at this metadata checkpoint or a production syntax freeze.
