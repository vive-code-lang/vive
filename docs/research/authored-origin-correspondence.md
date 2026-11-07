# Authored origins across elaboration — source review

Source review, 2026-11-07. This proposal follows the qualified bounded scope
flow in #316 and informs the internal experiment in #319. Inspected upstream
source is pinned in the links below. No upstream framework adoption, benchmark,
public facts profile or native guarantee follows from this research.

## Three useful mechanisms

Rust MIR keeps SourceInfo as a span plus a source scope. LocalDecl documentation
explicitly separates the syntactic lint scope from the variable lookup scope:
a name introduced by a binding must not shadow the prior name while its RHS is
being evaluated. SourceScopeData separately records inlined callee/call-site
relationships. These fields serve diagnostics/debug information; they do not
establish Vive custody or edit authority.
[Reviewed source](https://github.com/rust-lang/rust/blob/e3feeb59cd1bdd011a2bfcc0747b55125d9b8527/compiler/rustc_middle/src/mir/mod.rs#L835).

MLIR's FusedLoc groups several origins and optional transformation metadata
when rewriting combines operations. NameLoc can annotate a child location.
This is useful diagnostic provenance, but a set of contributing locations does
not select a unique before-evaluation event. Vive should preserve multiplicity
explicitly and refuse an ambiguous selection instead of taking the first
matching span.
[Reviewed source](https://github.com/llvm/llvm-project/blob/b258009541e2f350b917f798de424c4423a9764a/mlir/include/mlir/IR/BuiltinLocationAttributes.td#L157).

Clang SourceManager exposes spelling and expansion locations separately, and
provides immediate versus ultimate expansion operations. Its getFileLoc can
return an invalid location when a caller-selected expansion-depth bound is
exceeded. This illustrates that physical token text and expanded operations
need distinct queries, and that incomplete provenance needs an explicit failure.
It is not evidence of a resource-checking property.
[Reviewed source](https://github.com/llvm/llvm-project/blob/b258009541e2f350b917f798de424c4423a9764a/clang/include/clang/Basic/SourceManager.h#L1202).

## Proposed Vive consequence

Keep authored source/declaration/site identity, transformation lineage, final
checked Binding identity and machine admission as separate facts. A compact
internal ledger can bridge authored and generated syntax without introducing
runtime nodes or changing transport. The exact source revision participates in
identity; generated spellings and source locations are display information.

An authored binding becomes visible only after its RHS, and selected pattern
payloads only on their continuing predecessor. Map the authored statement's
before-evaluation entry, not all generated operations sharing its token. Cleanup
success/failure arms, acquisition refusals and trap continuations remain
recognized synthetic roles with no invented authored selection. The final
ordinary checker and full custody walk remain authoritative; a planning callback
or debug location must not stand in for them.

An accepted ledger needs unique live-object correspondence, explicit clone/clean
transfer, final declaration resolution, complete authored/synthetic accounting
and a frozen snapshot. A mutation to the ledger alone must invalidate the index.
Retain current bounded input/walk budgets and unavailable responses. Public
provider/compiler freshness, captured reply budgets and actual atomic editing
remain their separately qualified interfaces.

This is an inference from the reviewed mechanisms and Vive's current code, not
an upstream recommendation or a proof that the design is optimal. Evaluate it
on a useful custody-repair task with a manually frozen oracle before paying for
agent trials. Charge provenance teaching, context requests, verification and
repair alongside an equally focused handwritten Core control. The failed E05
2x screen remains a negative result; improved diagnostics alone establishes no
token saving, faster execution or smaller binary.


## Development placement

The [Surface origin plan](../../surface/tests/context/scope-origins/PLAN.md)
freezes 29 complete manual facts and seventeen fault/refusal groups before
implementation. The selected producer stays default-off; the separate internal
index preserves existing public/captured/editor unavailability. A candidate
implementation still needs independent review and product compatibility before
its runtime reuse or wider exposure can qualify.

This introduces no Core source or ABI contract. A future origin relation through
Core optimization or native rendering needs its own multiplicity, observation,
freshness and independent behavior controls. Diagnostic provenance alone cannot
supply that relation. Keep the existing value/use/transport research and the
Source/Core/native proof boundaries distinct.
