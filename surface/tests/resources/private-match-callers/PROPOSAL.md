# Future private copyable match callers

Source-only proposal after S031. No tracked changes, target/build/Git/network
commands or output calibration. Suggested subject:
`feat(surface): admit private copyable expression-match callers`.

The concrete gap is a PRIVATE helper with closed value inputs/result that binds
an expression-valued match and continues computing. Bare `return match` is
already normalized by Syntax.statement into statement-match return arms; it is
not missing. The four control Sources intentionally use that existing spelling.
Candidates bind selected:Pair/Choice from the expression match, save kept :=
selected, overwrite selected with another whole value, then return kept. This
requires later local work on the joined vector and preserves all independently
authored expectations. No field mutation or new syntax is introduced.

## Minimal Check-only contract

Keep the exact old scalarHeader: scalarOrResult result and every parameter.
Accept it unchanged, subject to the existing actual parameter mode.value rule.
For the NEW class only, require !checked.decl.isPublic, all value modes, and
headers drawn from scalar/scalar-payload Result, existing validated closed record,
or existing validated closed NAMED outcome types. The explicit private helper
predicate does NOT admit Result[Record,Code] headers in this cohort; existing
local/result transport elsewhere is not thereby removed or newly qualified.
A scalar/Result result with a record parameter is a useful member of this class.

Self-seed each newly admitted caller (!scalarHeader) into the EXISTING checkPure
root set before checking its expression sites. This checks the complete helper:
effects, every local/expression type, exact copied parameters/modes, ordinary
Source body and the transitive external/provider fence. Without that self root,
an unused private aggregate caller could hide resource/provider work elsewhere
outside its pure match subtree. Do NOT seed every private closed signature:
old private scalar/Result callers intentionally may own resources outside their
pure subtree and must retain that behavior.

The existing typed site visitor and whole-function purity checker remain the
only checkers. Exact nominal types, Model.copyableRecordShape/outcome shapes,
caller ownership walk, budgets and default numeric/public-scheme parameter/value
predicates are unchanged. No Model, lowerer, Core IR/native ABI or authority knob
is added. The unbuilt one-file IMPLEMENTATION.patch records this bounded seam.

## Actual visibility and lowering source

Resolve.Names.declaration returns `{d with value,name}`, preserving actual source
Decl.isPublic through ordinary canonical linking. Resolve.linkGraph separately
retains original visibility/origins. Package.Resolve.linked explicitly overwrites
function isPublic with declared logical member/scheme visibility; a public logical
package definition does not become eligible merely because its implementation
text omits pub. Forwarded declarations also retain declared public authority.
These are source facts, not a claim that callers cannot construct internal Lean
metadata. The public Source language must enter through real checked declarations.

Aggregate.matchValue already allocates complete vacant result lanes, restores
ownerFailure/full ownerParent/ordered ownerScopes at every branch, guards each
selected vector and assigns all lanes. Body.bindResult and assigned local homes
preserve the joined snapshot across subsequent whole-value replacement.
Lowering.invoke already carries private record/outcome return vectors and sends
raw helper refusal to the caller's current cleanup chain. In these actors, the
private helpers own NO resources; scalar public roots own the two duties. Existing
ordinary Err versus raw-trap finalizer handling remains unchanged.

Named helpers unpack their incoming Choice with an ordinary statement match.
Their OWN expression-match scrutinee is scalar-payload probe Result. This does
NOT widen the resource-graph expression-scrutinee rule to record payloads.
No Result[Record,Code] caller runtime claim, public aggregate native entry, owner
signature, helper mobility, scope/count/loop permission or new default is implied.

## Four complete Sources and sixteen manual histories

record-control/candidate and named-control/candidate use one private make_value
with closed Pair/Choice parameters and result. It saves the incoming value,
replaces that local parameter and then selects a guarded record/named value.
The candidates additionally save and overwrite the expression-joined local before
returning its saved vector. Controls use normalized statement-return matches.

Public run_plain/run_keep take gate:Gate0..1 and mode:Mode0..2, returning
Result[Score0..999,Code0..63]. Both call make_value as an ORDINARY Source call while
holding two ordinary or existing keep duties; the new helper must be pure even
without a pure-root call from the public entry, which tests the self-seed rule.
Root saves original Pair(2,9)/Have(Pair(2,9)), overwrites original, calls helper,
observes its snapshot unchanged, then overwrites that snapshot independently.

Record selected scores29/73 + caller29 + later snapshot37 + independent original92
produce187/231. Named selected29/73 + caller29 + snapshot Short3=33 + original
Short9=93 produce184/228. Correctly retained private joined snapshots preserve
these values despite selected being overwritten afterward. These constants were
authored before any target invocation; the approved local refinement changed
NO sixteen-row expectation or statement-control byte.

Per shape: plain normal/alternate, both unselected-invalid branches (same scores),
keep selected left/right traps, keep normal, and keep BErr4/AErr3 producing Err4.
All rows physically open A1/B2 and close B/A once, no C/D opens, finalizations
[1,1,0,0], no live resource. Raw selected traps use BErr64/AOk1, return false with
untouched outputs, and ignore those invalid cleanup payloads only on the already
trapped route. Main effects and provider inputs remain explicit in CASES.json.

Prospective baseline: controls admit; candidates refuse the current caller header
S_UNSUPPORTED. Future both treatments must share selected APIs and actual Core/
Reference/native observations under both call modes. No test has been run here.

## Controlled boundaries and exact additive adoptions

FENCES.json contains FOUR complete pairs: public record/named callers with all
signature types consistently made public (valid statement controls), an unused
private caller that acquires/settles its own owner outside the match (new candidate
must fail self-purity), and Result[Record,Code] caller exclusion. Actual control
admission and first failures must be preserved before refusal credit. Existing
non-value and owner capture fences remain referenced, never adopted.

ADOPTION-PROPOSAL.json preserves TWO exact historical rows: S030 aggregate-result
caller with its own expression match and S031 aggregate-parameter caller with its
own expression match. Both are private, value-only and pure with scalar-payload
probe scrutinees, so they fit conditionally after actual qualification. Preserve
original bytes, S_UNSUPPORTED statuses and receipts; do not rewrite them as old
successes. Other public/mode/provider/owner/caller categories remain separate.
