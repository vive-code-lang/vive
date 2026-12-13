# Keep a write policy private across an import

The [scalar client](client.vive) imports the [policy](policy.vive).
The policy converts a public writer outcome to a private `Pending`
variant. A known suffix can be retried. An uncertain write can be
confirmed or released. The [provider](../../match-return-arms/writer.vive)
returns the original owner when retry or confirmation fails.
The policy settles that owner on both an ordinary refusal and a failed
error-code conversion.

```sh
python3 -m unittest surface.tests.component.test_consuming_variant_source
python3 -m surface.tests.consuming_variant_cases
```

The replay uses six [original histories](../../resources/buffered-writer/uncertainty/CASES.json),
three [cleanup controls](../../resources/buffered-writer/uncertainty/CLEANUP-CONTROLS.json)
and the separate [close error](../../../authoring/consuming-variants/close-error-counterexample.json).
For the last case, the file actor first closes the descriptor and then
reports error 7. The published score is 2125824. No second terminal
operation may act on the consumed writer.

Reference receives scripted foreign replies and checks results, faults
and held elements. C checks the real file, events and custody with an
output pointer and a returned struct. A deliberate replay of the
uncertain bytes preserves the score but changes the file in three
histories. Both native layouts detect that change. The actor and host
file operations remain trusted.

## Earlier qualification

The [draft recipes](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/private-owning-variants)
and measurements below retain the original restrictions and control groups.

This packet adapts the retained fused writer policy; it is an informed reuse,
not a new independent runtime-policy cohort. Only the module declaration and
public scalar boundary domains change. The caller imports the policy through
its scalar API. Resources, owning alternatives and Core prototypes stay private.

The planned profile admits a private sum only when each resource payload is a
private ordinary resource defined in that same module. An owning arm contains
at most one owner and one scalar. Nested Result/sum payloads, public owning sums,
imported resource payloads and pending duties remain refused. A private consumed
variant prototype must use the same private local carrier family. The existing
checked binder and custody walk retain authority; no native owning API is added.

Independent component expectations cover qualified plans/finalizers, exact
scalar API closure, both explicit call strategies, privacy, payload bounds,
wrong phase, missing/repeated settlement, post-take reuse and finalizer errors.
An existing public resource-only helper remains Source-only at native export.
The record-metadata neighbor stays refused even though the record is copyable.
A separately admitted imported resource uses the same physical `Dirty` carrier
and a distinct Source finalizer/checked target; that does not authorize its use
as a local owning payload.

Before implementation, the module adaptation rejects at the private `Queued`
declaration with `S_UNSUPPORTED: named module outcomes require scalar payloads`.
That first refusal is distinct from any later admission result. Component tests
do not establish Core/native execution, file effects, freshness mutation,
token savings, general resource modules or a native theorem. Those need separate
receipts and original/additive/reused history attribution.

Against Root's candidate built frontend, the separate component run passes
13 methods normally and with optimized Python, both actual exits0. This is
development admission/metadata evidence; it is not a fixed-revision runtime
qualification or evidence that a native policy was executed.

The later [finite runtime and full regression](QUALIFIED.json) pass at separately
recorded pins. Six original writer histories and three cleanup controls produce
18 Reference / 36 native observations; six reused same-score replay faults are
detected. The later CloseErr7 holdout adds two Reference / four scripted native
score-only observations. All129 commands have expected status, runner and
supervisor exit0. Both call modes preserve the closed scalar API.

The first full run fails only query-control setup under Lean's bundled Clang;
the corrected system-compiler PATH passes2,792 tests with unchanged HEAD. Both
receipts remain separate. Ten native executables were retired, recovering
270,336 allocated bytes. This evidence does not admit public owning contracts,
prove native correctness or establish token/performance/deployment gains.
