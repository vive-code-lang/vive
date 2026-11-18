# Private scalar return contract inference

Prospective Surface-only packet under #434. No implementation, build, Source
checking, Core execution or native execution was performed by its author.
Root must review and freeze these independent expectations, admit every control,
and preserve old candidate missing-result refusals before permission changes.

## Contract and small implementation seam

Only an ordinary private monomorphic statement-bodied function may omit its
scalar result contract. Its one shared signature result cell must acquire an
exact declared numeric domain or intrinsic Bool through watched discovery.
Public, interface, provider, generic, owner, view, record and outcome results
remain explicit. Equal numeric ranges do not imply nominal equivalence. A
numeric literal alone does not choose a nominal domain.

PrivateInputs.lean already runs before checked bodies (Elaboration.lean:
checkPrepared), with observable signature cells and dependency wakeups. The
current Signature.result is Ty (Solver.lean), not a result cell. Allocate a
fresh Some Ty cell for explicit returns and fresh None only for eligible omitted
returns; share that exact cell at probe calls and scan returns. Do not create a
new fresh unknown for each call or each scan. Current discovery learn deliberately
ignores clashes between two already-ground cells: actual solving must still
report those conflicts at a real Source site. Resolve and require a concrete
scalar result before checked-body inference, leaving Problem.result as Ty.
Resolve final signatures consistently before assemble/API publication.

Do not add a second whole-body typecheck or return-expression prepass. Preserve
the existing watcher worklist and ordinary checked body pass. Review all current
signature-result consumers: Expressions direct helper calls and match anchors,
PrivateInputs scan/probe, Elaboration formals/infer/finish and imported ground
signatures. Templates retain their separate result contract and request path.
Numeric conversion discovery visits its operand without imposing the destination
nominal. Do not run solveDefaults early to invent an omitted private result.

## Independent controls and useful coverage

The main control already uses inferred private inputs. Candidate removes only
six explicit private return arrows/types. Six manual inputs test typed public
return -> relay -> branch -> leaf propagation, successful checked addition,
addition trapping before a wider conversion, and Bool inversion. An uncalled
helper has an explicit N constructor in its body, proving that calls are not
required when there is a unique independent nominal fact. The order pair
reverses declarations and branch/call occurrence order but reuses these histories.

CACHE.json adds only two distinct manual states, original 3/N and edited 7/Other,
then restores the original. The public header and selected API remain identical.
One persistent cache path and Source location must observe the changing private
result nominal. It is not sufficient to clear caches between edits. No cache-hit
count or new cache format is promised.

API-SELECTION.json uses exact selected public function roots from
Driver/Interface.lean. The single module has no public record or resource, so
Resolve/Names.lean leaves these type names unqualified. Internal inferred domains
must not leak into the cache run API merely because they appear in its body.

## Fences and preserved boundaries

FENCES.json contains complete valid controls for the conversion-only ambiguity,
equal-range N/Other clashes in both occurrence orders, public and generic return
omission, non-scalar record and Result omissions, and anchored recursion. Check
controls first; new refusal must be intentional rather than an unrelated parser
failure. Existing local unanchored match literals remain refused: global callable
signature discovery does not grant inference from arbitrary later local uses.

Current missing arrow rejection is S_UNSUPPORTED in Declarations.functionDecl,
not S_SYNTAX. The proposed post-change codes are frozen before execution but
Root must review the unsupported non-scalar diagnostic choice before adoption.
No ownership, effects, resource certificate, ABI, native calling convention,
numeric-template profile, broad backend or performance permission changes.

## Next executable action, owned by Root

Freeze this packet and API projections; admit explicit controls, inspect exact
private signatures, selected API and both inline/shared actual Core paths; save
old candidate S_UNSUPPORTED refusals. Then implement only the eligibility and
shared signature-result-cell seam. Qualify the six manual rows with the unchanged
2-input scalar publication observer, both call modes, and preserve trap sentinel
and canaries. Run the same-cache original/edit/restore check. Record actual child
statuses and failures without rewriting these expectations. Broad full suite
waits for a stable compiler checkpoint, rather than duplicating every small step.
