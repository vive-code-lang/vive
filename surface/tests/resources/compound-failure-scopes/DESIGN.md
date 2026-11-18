# Compound joins inside admitted failure scopes

Proposed, source reviewed, unbuilt and unrun. No tracked changes. Suggested subject: `feat(surface): admit compound joins in checked failure scopes`.

The existing lowering can support this bounded Source feature. The safe minimal change is **not** a global policy-fence deletion: carry the existing successful FailureScopes profile from Frontend through Pipeline to Ownership.Check, defaulting to the empty profile on every other entry route. The accompanying three-file patch does this. Its private Walk flag derives from marked, standalone, non-count, non-loop profile metadata. No CLI, Source syntax, provider JSON, package schema, calling convention or Core change is proposed.

This metadata is a trusted internal compiler route fact, not an unforgeable or independently validated certificate. Lean callers can construct Profile; the public language cannot supply it. Existing exact typed function/site certification, subtree purity, ordinary finalizable-duty eligibility, exact nominal errors and ordered sameState checks remain the actual per-site authority. A caller must not attach unrelated profile metadata to arbitrary checked units. Package/direct checks retain the default-denied compound-policy fence; their existing scalar-scope behavior is outside this change.

## Source seams and reason

* `Frontend.admit` calls `FailureScopes.admitGraph` on the original lexical graph before linking (Frontend.lean:37), enforcing uniform policy per function, private resource declarations throughout the graph, no private operation units, enclosing Result, no incoming owners, current modular/loop/count and complete-propagation restrictions. It already retains this Profile in Frontend. Forward that same value at its Pipeline.checkUnits call.
* `Pipeline.checkUnits` forwards this value only to Ownership.checkUnits. Package.Sources.lean:248 calls Pipeline directly and supplies no profile. Do not repair or widen the pre-existing scalar package route incidentally.
* `Ownership.Check` adds the existing Profile to its prepared Context and derives private per-function Walk route eligibility. Replace only the existing compound/policy rejection condition with an additional default-denied route check. No ownership, shape, purity, helper, pending, retained, operand, loop or owner-count predicate changes.
* `Aggregate.matchValue` (Aggregate.lean:120ff) snapshots ownerFailure, the complete ownerParent map and complete ordered ownerScopes; restores all three before and after each arm; checks equality after scrutinee/arm/join; guards the complete selected vector before assignment. `sameOwners` compares all map entries and scope order. The existing Body lowering dispatches these checked shapes here. No vector connector is needed.
* `Ownership.Lower.track`/`clean` preserve raw refusal chains. A selected conversion/payload/padding trap reaches those cleanup links, attempts remaining finalizers and stays an outer trap. Cleanup intentionally does not guard ignored finalizer payloads on that already-trapped route.
* `Ownership.Lower.returnError` removes each duty before its terminal call, walks ownerScopes in reverse and uses the ordinary guarded source call. Keep preserves the original error; replace overwrites it on each ordinary terminal Err, so the last failing outer terminal wins. A malformed terminal payload traps before keep can discard it; the already consumed duty is not finalized twice. Whole-statement `?` shares this path. Successful exit still requires explicit lawful LIFO settlement.

No native correctness theorem, performance improvement or measured authoring reduction is claimed.

## Complete prospective packet

`/tmp/vive-compound-failure-scopes-packet-20261118` contains four complete Sources and CASES.json. Statement-helper controls already express the same value computation under identical using scopes. Expression candidates replace only that call with an aggregate-producing match, using semicolon arms. Both policy entries take exactly two scalar inputs and return scalar-payload Result. Ordinary acquisition/finalizer providers are the existing stack-four provider with original callback/header/model bytes.

Eight independently selected rows per shape (16 total), identical scalar expectations across record and named-outcome actors:

| History | Policy | Flow, gate | B terminal; A terminal | Result |
|---|---|---|---|---|
| full successful selection | keep | 2,0 | Ok0; Ok0 | Ok29 |
| alternate successful selection | replace | 2,2 | Ok0; Ok0 | Ok23 |
| ordinary Err from score | keep | 0,0 | Err4; Err3 | Err29 |
| ordinary Err from score | replace | 0,0 | Err4; Err3 | Err3 |
| explicit B terminal propagated by ? | keep | 1,0 | Err4; Err3 | Err4 |
| explicit B terminal propagated by ? | replace | 1,0 | Err4; Err3 | Err3 |
| selected Positive(1) guard trap | replace | 0,1 | Err64; Ok1 | outer false, output untouched |
| ordinary Err with malformed B payload | keep | 0,0 | Err64; Ok0 | outer false, output untouched |

All rows acquire A1/B2, physically close B then A exactly once, leave no resource live, and never open C/D. Score29 consumes both Pair fields; score23 uses Pair(2,3) or Short(2). Named Choice has asymmetric branch widths, exercising actual constructor padding in successful Short selection. Expected constants were authored without compiler/runtime/model output. Candidate old-code admission is expected to refuse S_UNSUPPORTED; controls are expected to admit. These are baseline expectations, not run results.

## Historical adoption and remaining fences

Only these existing explicit keep negatives become additive adoptions if Root verifies their literal controls/candidates with the original finalizer-owned-results provider:

* `surface/tests/record-match-value/FENCES.json`, row `resource-graph-compound-join`.
* `surface/tests/outcome-match-value/FENCES.json`, row `resource-graph-outcome-result`.

Preserve those original JSON bytes, old expected statuses and historical receipts. Add current adoption metadata referencing their exact row IDs and source bytes; do not rewrite frozen files. Their picked binding is unused, so they demonstrate admission only; the new actors supply observable aggregate semantics.

Required continuing refusals: default/direct/package pipeline metadata; module/count/marked-loop profiles; mixed policy; public resource graph; incoming owner parameters; pending/retained/operand/carrier duties; owning/nested-outcome values; record-argument/aggregate-result helpers inside the pure expression subtree; mismatched nominal or error/finalizer origins. Some precede match admission in the lexical validator; keep each original control and diagnostic code rather than claiming all are newly site-level checks.

Next executable step belongs to Root: review/freeze Sources and manual cases, baseline both pairs and historical adopted rows before compiler changes, then add focused component checks for exact permitted sites/default-denied entry metadata, build and run the provider-bound Reference/native cohort with actual generated headers and independent sentinels. No targets have been run by this agent.
