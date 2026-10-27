# Named outcomes across pure modules

Status: Surface-to-Core qualification passed. The original eighty cases and the
eight later binding holdouts retain separate freezes and execution records. The
paired S-MODULE-002 reference is being composed; the Core source review stays
separate from the actual tool build used here.

Reuse the existing named `sum` syntax and contextual constructors. A sum's nominal
identity is its declared module path plus its name; aliases, directory movement
and diamond imports preserve it. Equal alternatives/layouts in different modules
do not permit interchange. Tags are interpreted within a determined outcome
contract. Bare scalar calls inside payloads still resolve in their defining
module, including `Value(Value(n))`; unrelated entry helpers cannot capture them.
Qualified names continue selecting public types/functions, not opening a tag
namespace. Ambiguous helpers named after their own result alternative reject.

A public sum must have public scalar payload domains (or Bool), even when unused.
Public result signatures may name only public sums with closed payload contracts.
Private sums/helpers remain private. Payloads retain the existing zero-to-three
copyable scalar limit; nested outcomes, resources, generics and records remain
excluded. Public outcome inputs remain unsupported. Private typed/inferred
copyable outcome inputs retain the existing monomorphic rules.

Both root variants run the [80 literal cases](cases.json) under both call
strategies, Core admission, Reference and native O0/O2/ASan+UBSan with Clang/GCC.
Cases cover direct/diamond calls, typed locals, value copies/reassignment, all
alternatives, two/three payloads, private outcome inference, matching and explicit
Result conversion. The entry with the misleading scalar Value helper must agree
with the clean entry. Declared tags and inactive zero words retain the existing
named-outcome ABI; traps preserve every caller output sentinel.

The [thirteen refusal witnesses](rejections.json) fix visibility, nominal mismatch,
public input, nested payload, ambiguity, incomplete matching, constructor inference
and missing lexical helper boundaries before implementation. Retain at least one
admitted payload-order mutation as a behavior-sensitive negative control.

API queries expose root-public sums and public result closures, including their
ordered alternatives and required scalar domains. Imported unused/private sums
and their implementation-only domains must not leak into root API responses.
Selected APIs include only the selected closed contract. Body-only edits retain
fingerprints; reordering alternatives changes their ABI/fingerprint. Core uses
its existing word slots/calls/guards/export transport. No Core operation, foreign
grant, runtime sum object, resource connector or native proof is introduced.

The preimplementation follow-up also freezes an explicitly qualified public scalar
`Value` helper. It remains a function inside a payload and cannot become a tag
when used directly as an outcome return.

## Scalar-helper binding holdout

The original eighty cases passed actual Core/Reference/native at `a83ac44d`.
A later inspection found that a scalar-returning helper sharing a tag name lost
private outcome-input inference in an unannotated local binding; renaming only
the helper admitted the same program. The eight [binding holdouts](binding-holdouts.json)
are frozen before that repair. Unknown argument contexts must remain conservative;
a definitively scalar binding must use its known function-result contract.
The original corpus and its execution pin remain separate.

## Recorded execution

The [initial cohort](../../../../docs/spec/results/surface-module-outcomes-initial.json)
ran at `a83ac44d`: 320 Reference /960 native observations per compiler. The
[complete follow-up](../../../../docs/spec/results/surface-module-outcomes.json)
ran at `19810400`, with Core tools built from `a83ac44d`: 352 Reference /1,056 native
observations per compiler. Both use Clang/GCC, both roots and lowering strategies,
O0/O2/ASan+UBSan, thirteen located refusals and an admitted swapped-payload control.
All 352 follow-up sanitizer execution stderr files per compiler are empty;
compiler/export streams are separate. Full records and strict corruption checks
are retained. These finite observations are not a general compiler/native proof,
resource-module claim, performance result or source-token saving.
