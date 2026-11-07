# First same-function slice — Root decisions, 2026-11-07

Private independent contract, source-only and unrun. These decisions supersede
the earlier placement/owner-bound proposals; they are selected before feature
implementation and are not claims about old diagnostics. No new grammar, Core
ABI, runtime, default, public basis or edit authority.

- A newly mixed root-defined function has at most one simultaneous live Source
  owner. This is neither a total-acquisition limit nor a new global rule for all
  functions. Typed producer-helper calls while an owner is live are outside the
  profile. Use actual OwnerCall/TransitionCall/owning VariantCall plans and the
  transitive typed Source call graph; optional optimizer summaries cannot grant
  admission. Count stored owning alternatives and selected payload owners too.
- Preserve ordinary pattern/type/custody precedence. Complete ordinary checking
  runs before selecting collected new-profile violations. A second direct
  acquire while an owner is live is new S_SCOPE at that acquiring call. The
  existing acquiring-scalar-helper cause remains S_RESOURCE at the helper call.
  The proposed mechanism is closed profile data in the existing ownership walk,
  not a new callback or a second custody authority. Final ordinary Checked
  validation is mandatory after continuation elaboration.
- The sole scalar Result pattern is in the root-defined function's immediate
  authored statement list, after its one using marker. It need not be adjacent:
  pure/fallible scalar prefixes and retained Result binds are admitted controls.
  For this slice, any typed explicit consuming-owner operation in that prefix
  is S_SCOPE at the taking call, including a branch that consumes then returns.
  Thus after-close's selected anchor is close_reader at14:11, superseding the
  earlier proposed pattern-tag anchor15:3. Before-acquisition and nested-block
  patterns select S_SCOPE at their authored pattern tags.
- These placement exclusions are temporary profile bounds, not permanent S0
  design. Newly mixed functions have no loops and imported mixed functions are
  outside this slice. Old nonmixed profiles and imported unmarked helpers keep
  their existing rules. Owning/VariantCall pattern causes retain precedence over
  new profile checks; a missing/mismatched provider is never such a control.
- Err(e), Ok(_), local Result RHS, Bool payload, distinct RHS/enclosing error
  domains, successful fallback after explicit close, and fallible-prefix pairs
  in additions/ are included. Preserve their full manual API and behavior rows.
  In particular discard does not suppress produced Byte64 validation, ReadCode64
  still traps when enclosing Code permits64, and prefix refusal performs zero
  reads. Existing main32 policy answers, six programs and exact budgets remain
  byte-identical; additions/preservation.json records their pre-addition blobs.
- Capture raw pattern IDs only inside check_parsed after its actual parse. Keep
  exact function/node/tag associations and one-use checks, global raw-before-
  clone/final budgets, original skeleton metadata and fresh Binding/Type state.
  No metadata marker may become a semantic Node or duplicate a continuation.

## Admission-only additions

additions/admission.json and its six policy-specific sources freeze three causes:
A01 extra direct acquire S_SCOPE at13:9; A02 scalar acquiring helper S_RESOURCE
at23:11; A03 conditional taking prefix S_SCOPE at13:13. These are manual authored
anchors, not compiler output; exact message wording is unselected. There is no
Reference/native replay or one-open-observer claim for these controls.

Typed owning-variant/transition producer closure coverage is METADATA-ONLY here:
the real representations and required closure seeds were source-reviewed, but
this packet supplies no fully valid matched owning-variant Source program for
that additional cause. R07's real VariantCall pattern refusal does not fill that
gap. Do not report a missing-provider refusal as coverage. A future matched
program is needed for actual qualification, not to invent a new interface now.

No admission-policy question remains from the requested three controls. Remaining
work is Root's independent packet review/freeze, implementation, and meaningful
qualification; this source packet establishes none of those outcomes. Eventual
freeze is a separate Conventional Commit, e.g.
test(surface): freeze same-function pattern scope controls.
