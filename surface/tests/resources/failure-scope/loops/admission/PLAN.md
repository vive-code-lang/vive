# Bounded normal failure-cleanup loops

**Historical proposal frozen before implementation at `fcf17d09`.** Normal
admission was closed at that source. The bounded path now has its separate
[normal qualification and paired rule](README.md); the proposal and literal
expectations below retain their original scope.
Checkpoint `696cbf2f` qualifies the private typed rewrite, its independent runtime
and native text-size gates, and admitted wrong transformations. Public promotion
is a separate change. Preserve the old closed-loader receipts with their original
source pins; they are historical controls, not expectations to overwrite.

## Proposed boundary

Extend S-OWNER-012 only for one standalone Surface module with private synchronous
resources and an explicit checked Core provider. A loop-bearing marked function
has exactly one marked acquisition, outside every loop, no incoming owner, one
failure policy, and a scalar Result with matching acquisition/finalizer errors.
Other existing profiles, including private non-loop modules, retain their rules.
Import graphs with marked loops, public resources, operation units, pending
duties and acquisition/owner transitions inside loops remain rejected.

Conditions, back edges, break and continue retain exact entry custody. Ordinary
read refusal and explicit error return can settle the marked owner and return
the exact selected error. Success still requires explicit consumption. Error
zero, invalid provider payloads, malformed ignored cleanup errors, trap output
nonpublication, shadowing and loop targets keep their existing meanings. There
is no termination, native-fault cleanup or async guarantee.

For newly admitted loop bodies only, use the already qualified typed same-tail
pass before complete ordinary rechecking. Existing non-loop products and the
internal probe's default remain unchanged. Preserve the origin-merge record;
public admission metadata must truthfully distinguish an admitted source from
the separate private probe. Do not expose a new user optimization switch or
change a guard, provider grant, callable ABI, resource identity or budget.

## Independent public-tool gates

The [case manifest](cases.json) fixes accepted source families and refusal
neighbors before loader changes. Positive forms use the original twenty reader
histories and the five literal terminal holdouts; both policies and both callable
strategies must pass actual normal emission, Core admission, separate scripted
Reference and physical O0/O2/fatal sanitizer observations. Retain the malformed
cleanup cases and admitted wrong-break/shadow/nested controls. Their intended
answers do not change to match the implementation.

First run the manifest against the current normal loader and retain its closed
baseline: 96 tool operations, comprising 86 refusals and ten revision inspections
that return the authored body with `validation:surface-check-failed`. That existing
editor recovery response grants no language/emission authority and must remain
available for repairing invalid code. Do not mistake process exit zero for a
successful Surface check. The context interface is the existing
`surface/tools/context.py` script, not a new Surface subcommand. Then qualify normal `check`, selected API, context retrieval and
revision inspection for every positive form. They must describe the authored
source and complete provider-bound revision, not an expanded body or a private
experimental success label. Root/private-body edits and provider/retarget changes
invalidate old revisions. Check both public callable lowerings and explicit
foreign-module grants; an isolated emitter is insufficient.

For negatives, run the actual normal CLI and require the intended diagnostic,
no traceback, unchanged source and no output/map publication. Existing explicit
unmarked loops and non-loop failure bindings keep their qualified behavior.
Do not weaken a custody test to make a loop join succeed. A changed acceptance
rule needs an explicit new positive fixture, while its old refusal report stays
historical.

Before publishing, repeat all eight matched artifact rows through the normal
path. Require no text regression against qualified explicit controls, retain
complete ELF/dependency sizes and disclose that earlier text reductions did not
shrink complete files. Compiler costs and whole-agent minimum 2x gates remain
separate; this is not a production syntax freeze.

## Paired review before implementation

Review Surface S-OWNER-005/006/012 and VC-003/004/011/012/015/018/019, the companion
Core text and shared compatibility profiles. Core's existing control flow and
both-exit resource signatures should suffice. Claim shared spec paths through
the project board, record why Core's instruction/ABI rules remain compatible,
update affected admission fixtures/metadata and regenerate both HTML readers.
A paired edit is not permission to broaden the profile past these gates.
