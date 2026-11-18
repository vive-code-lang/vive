# Next implementation candidate: pure aggregate-result helper reuse

Future proposal after the guarded full. No tracked edit, build, target, network or
output calibration. Suggested subject:
`feat(surface): admit pure aggregate-result helpers at resource matches`.

Recommend this reusable library composition before general while-body compound
permission. Normal while scopes and complete aggregate snapshots make the latter
plausible, but it primarily opens another context and retains its existing
single-marker restrictions. Pure aggregate helpers let ordinary resource clients
factor repeated value construction and use named helper results or projections
inside existing certified match sites. General async/traversal/loan connectors
still need their own checked runtime/adapter authority; do not claim old #75/#78
or recovered feature limits mean all basic resource/library calls are missing.

## Actual source seam

Ownership.Check.pureScalarExpression already admits exactly checked procedure
calls and traverses their arguments, collecting the callee roots. It supports
closed record/outcome node types and projections. certifyScalarMatchSites then
calls Elaboration.Templates.checkPure, which presently insists that every reached
callee result AND every checked expression type be scalarOrResult. This rejects
two-hop helpers returning Pair or Choice even though ordinary Source calls with
those exact results already lower.

Small implementation: add ONE optional admitted-value predicate to the existing
Templates.checkPure traversal, defaulting to its current scalarOrResult env.
Use it only for f.result and f.exprs' value types. At the Ownership call, supply
scalarOrResult OR Ownership.copyableRecordShape OR copyableOutcomeShape. Keep
helper f.params ALL scalar, modes/custody checks, body-statements requirement,
empty inferred/annotated effects and transitive no-external-provider traversal
unchanged. Numeric template instances/checkPublicPure omit the new argument and
retain the exact current scalar predicate. Do not import Ownership into Templates
or create another purity checker; the caller supplies existing shape predicates.

No helper can acquire a new closed type by layout similarity: Model's admitted
copyable shapes reject owning/tagged carriers and recursively validate scalar
record leaves, finite word width and existing outcome payload restrictions.
No record/outcome parameters, public owner/native ABI, type default, generic
result generalization or provider permission follows. Source/library exact
nominal contracts remain the authority.

IMPORTANT separate caller fence: certifyScalarMatchSites scans EVERY function
with its OWN expression match and still requires scalar/Result caller result and
value parameters. This proposal does NOT admit aggregate-returning helpers whose
own body contains an expression match. All drafted aggregate helpers use ordinary
constructor/relay returns (named leaf uses if plus returns), so they do not ask
for that extension. A complete refusal pair in FENCES retains this limitation.

## Existing checked lowering

Aggregate.matchValue already handles selected record/outcome vectors and restores
ownerFailure, complete ownerParent and ordered ownerScopes around every arm.
Ownership.Lower.sourceCall delegates linked pure calls to Lowering.invoke;
invoke allocates complete vacant result lanes, branches raw refusal to the current
cleanup chain, moves returned vectors and clears temporary outputs. Body/Layout
already supports ordinary helper result guards and projections. Inline/shared
emission must each undergo actual Core admission and independent execution; no
new Core IR/ABI or native theorem is implied by the source argument.

## Four complete Sources and sixteen manual histories

record-control/candidate and named-control/candidate share all helper declarations.
Controls construct values inline. Candidates call two-hop scalar-argument helpers:
pair_relay -> pair_leaf or choice_relay -> choice_leaf. pair_leaf constructs a
Pair after a dynamic Tiny guard; choice_leaf constructs Have(Pair) or Short.
No aggregate helper contains its own expression match. Public APIs stay closed
scalar/Result with two actual inputs gate:Gate0..1, mode:Mode0..2 and Score0..99,
Code0..63. All Pair/Choice/Lease/terminal contracts remain private.

run_plain keeps two policy-free ordinary owners, performs the compound join and
a second scalar-result match projecting a returned Pair, then explicitly settles
B and A. Both finalizer Results are evaluated/guarded before selecting an error.
run_keep uses already-admitted keep scopes with the same two value sites.
run_projection uses keep scopes and only the scalar-result match whose selected
arm calls a record-returning helper and projects its field. This independently
exercises helper-return transport when the match result itself is scalar.

Per shape, CASES has eight hand-written literal histories:

| Entry | gate,mode | Expected |
|---|---|---|
| run_plain | 0,0 | Ok31 = Pair(2,9) score29 + projected left2 |
| run_plain | 1,0 | Ok76 = Pair(7,3)/Short(7) score73 + projected right3 |
| run_plain | 0,2 | Ok31; invalid right-arm work is unselected |
| run_plain | 1,1 | Ok76; invalid left-arm work is unselected |
| run_keep | 0,1 | selected left guard traps |
| run_keep | 1,2 | selected right guard traps |
| run_projection | 0,0 | Ok2 |
| run_projection | 1,2 | projected selected helper guard traps |

All normal rows open A1/B2 then close B/A with Ok0; result words [0,31], [0,76]
or [0,2]. Selected-trap rows return outer false with untouched output words,
close B Err64 then A Ok1 exactly once and leave no owner live. These terminal
payloads are deliberately outside Code/Done and ignored only on the already
trapped raw cleanup route. Finalizations [1,1,0,0], no C/D opens. No finalizer
ordinary-refusal runtime case is claimed by this compact cohort. Record/named
projection rows deliberately repeat a common Pair-projection mechanism; do not
count them as distinct shape-specific projection semantics.

Prospective baseline: controls admit; candidates refuse S_UNSUPPORTED at the
existing pure-callee closure (before any new predicate is supplied). Values are
independent literals, not compiler outputs. Actual old failure diagnostics and
all first control failures must be retained if baseline differs.

## Continuing gates

FENCES includes complete paired recipes for scalar-only helper parameters,
nonempty effect annotations with proper public spawn authority on BOTH controls,
exact wrong record nominal, and the unchanged aggregate caller-with-own-expression-
match fence. It also embeds the exact existing hidden-external-provider pair
with its original provider references, plus preserved resource-consuming helper
references. Controls must actually admit before refusal is credited; old metadata
and receipts remain unchanged. A generic template using an aggregate helper
must still fail its DEFAULT scalar purity predicate, independently of Ownership.

The guarded full remains the next prerequisite. Root may review/freeze these
four Sources and literals now, then baseline before implementing the two-file
optional-predicate change. This draft claims no whole-agent cost or speed gain.
