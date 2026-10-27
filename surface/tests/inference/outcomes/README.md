# Exact private outcome inference

This corpus is frozen before implementation. It extends the existing monomorphic
private scalar inference to **copyable closed outcomes**, using the same syntax.
The candidate can omit a private input annotation when exact calls, typed local
bindings or an explicit return contract determine that input's nominal contract.
It does not infer an outcome from constructor spelling alone, choose among
same-layout nominal types or turn one function into a polymorphic definition.

`program.vive` removes only private outcome parameter annotations from the existing
parameter program. The unchanged 176-case oracle in `../../parameters/cases.json`
must still hold. Independent additions in `cases.json` cover return constraints,
aliasing, typed bindings, call chains, named/empty alternatives, parameter snapshots
and lexical shadowing. Replay both declaration orders; order must not select a
different contract or change acceptance.

Conflicting exact contracts, unconstrained inputs and ambiguous constructors must
refuse. Public inputs, Core binding inputs and opaque-owner access modes remain
explicit. Do not infer owners or owning outcomes. Preserve the original historical
unannotated-parameter refusal record and mark its specific now-resolvable source
as promoted, rather than rewriting old evidence.

Before adoption, run actual Surface → Core → reference/native observations with
inline/shared emission and Clang/GCC at O0, O2 and sanitizers. Include both accepted
argument-swap/alias mutations from the original parameter corpus, and compare
emitted Core with the explicitly annotated control. Count the complete source,
not just the deleted parameter lists. Inference removes repeated facts, not checks,
resource duties or independent behavioral validation. Whole-agent efficiency and
the minimum 2x Surface/Core gate remain open.

The implementation should solve only bounded exact constraints. Constructors need
an already determined context; matching alone does not select a nominal outcome.
No search through candidate libraries, widening, implicit conversion, generics,
new runtime root or ABI change is part of this experiment.

The source/case freeze is `c4eb1e2`. The implementation is under qualification:
142 unit groups pass and all five original entries emit the same Core text as
their explicitly annotated controls in both strategies. A replacement assignment
does not establish a missing parameter's entry contract. Exact discovery stops at
a fixed point and has a hard 64-pass limit; the ordinary checker still validates
all uses, conflicts and custody. Full native evidence and paired status updates
are required before publication of the capability.
