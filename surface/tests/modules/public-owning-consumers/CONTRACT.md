# Public Source-only stored-sum consumers: frozen experiment

Preparation only: no implementation, target admission, runtime or build executed.
No new rule/edition/error ID assigned. Suggested handoff subject:
`test(surface): freeze public stored owning-sum consumers`.

## Matched source and concrete reuse

`sources.py` materializes three-module graphs with unchanged writer_contract and
native provider/actor. It contains literal ordinary-brace Source; no #436 short
arms are used. `writer_policy` declares public Guard0..1, private Tiny0..0 and one
public finish helper with explicit scalar extras and scalar Result output.

- Control: finish takes Dirty, flushes inside, stores the returned WriteState,
  then executes the existing guard/match/close-discard-release policy.
- Candidate: the client flushes/stores WriteState, then transfers that exact
  nominal to public finish. The match/guards/terminals are identical.
- Both have exactly one shared policy helper. Client A maps Ok0/Errcode to scalar
  0/code. Client B deliberately stores the copyable scalar Result before match
  and maps Ok/Err to scalar1/0. Every client passes `p.Guard(gate)` explicitly;
  equal-range local Guard and writer_policy.Guard do not silently unify.

Each of the four treatment/client graphs is materialized into a fresh directory:

```python
entry = sources.materialize(directory, repo=repo,
                            treatment='control', client='a')
# treatment is control/candidate, client is a/b; entry is client_a/b.vive.
```

API queried at writer_policy.vive selects its public finish; client root APIs
select run. Two importing clients exercise canonical imported public symbols,
not an alias, placeholder, inlining-only policy or cloned declaration. Current
control admission0 and candidate visibility/profile refusal2 are hypotheses to
observe before implementation. Save the first exact actual diagnostic; earlier
errors must not be relabeled as the intended visibility refusal.

## Frozen inputs, publications and effects

CASES.json references the unchanged13 row IDs/inputs/stimuli and COMPLETE native
actor objects in incoming-owning-sums/EXPECTATIONS.json, pinned by blob/SHA256.
ORIGINS.json pins source inputs; it is not a tool-build/provenance certificate.
The new literal table is authored before execution, independently of targets:

| Contexts | Client A | Client B |
| --- | --- | --- |
| Clean, known-suffix discard, Unknown no/complete progress, unused confirmation | true/[0] | true/[1] |
| Unknown partial progress, consuming release Err7 | true/[7] | true/[0] |
| Three pre-match traps, three post-match traps, Code64 | false/[] | false/[] |

Each false case retains raw987654321; each true case publishes its exact word.
Reference must report0 held elements. Native must equal the referenced ENTIRE
actor object, including states/liveness, bytes/file data, events, selected terminal,
write/close counts and cleanup. Do not infer success from only a scalar/empty heap.
B's scalar Result storage adds no provider effect. Err7 consumes Uncertain once;
B's scalar0 is normal completion, never a guard trap or permission to release twice.

The13 contexts are informed reuse: six original stimuli, six existing helper trap
contexts and malformed-payload control. No new independent histories. Candidate
Code64 fails while its client stores the provider result, before policy entry;
the control validates the same payload inside finish. Credit only their respective
cleanup location; no entry marker or helper-entry claim. Unchanged actor supports
release Err7, not arbitrary close/discard errors. No new actor/default/scenario.

## Public contract and authority

CASES.json freezes exact qualified function/type schemas, public closure,
surface_only and explicit take access. API of candidate finish closes over
writer_policy.Guard plus original WriteState/resources/Code/DoneValue; control's
public API exposes only its incoming Dirty and scalar contracts. Body-only Tiny,
Byte/other outcomes and private finalizers must not leak into that selected API.
The normal context with dependencies must retain original qualified trap-finalizer
origins; seeing those origins grants no permission to call private functions.
Scalar client APIs omit resource/sum tables and owning classification.

Retain exact stored provider mapping; one explicit take, one ordinary finalized
owner per alternative and at most one Bool/domain scalar; scalar extras/results.
NEGATIVES.json freezes private type leaks, access/inference/extra-owner violations,
wrong same-physical nominal, foreign rebinding, private finalizer calls, omitted
Guard conversion and owning-input aliases. Existing #435 custody/mode/refinement
refusals stay unchanged. These negatives may be masked by today's public gate;
only an actual later semantic refusal qualifies the deeper check.

Both control/candidate finish native entry attempts must ultimately refuse S_ENTRY
(inline/shared), with public Source API still accessible. Current candidate may
stop at the earlier public profile gate; the admitted control isolates S_ENTRY.
Public visibility never grants native owner ABI/provider rebinding/finalizer rights.
Scalar roots retain ordinary declared provider trust/grant requirements.

## Qualification still to run

Root owns baseline, implementation, commits and tool builds. No execution until
Root explicitly releases. Use fresh absolute output and exact revision/prebuilt
tool/input guards; preserve each argv/stdout/stderr/actual exit and first failure.
After admission, proposed matrix is104 Reference and208 native O0/O2 observations
(13contexts ×2clients ×2treatments ×inline/shared; native has2 optimizations).
Those are repetitions, not312 independent histories or completed passes. Native
uses existing actor/header/host and explicit provider grants, no entry marker;
retire only owned ELF outputs after last consumers. Source-only API/edit freshness
and same-API policy-body cache invalidation require separate existing-tool checks.
No new ABI/representation, Core tested-sufficiency, native theorem, complete task
cost, performance or2x claim follows from this packet.
