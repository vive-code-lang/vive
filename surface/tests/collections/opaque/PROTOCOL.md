# Opaque resources across Surface modules

This qualification reviews corrected peer candidate `2f366d72` after `d5527443` and the earlier two-client
freeze `5edd5665`. These new checks are authored after inspecting that candidate;
they are independent requirements, not blinded holdouts or a preimplementation
freeze. The original vector expectations remain unchanged at `61e26a79`.

A module may publish a nominal resource with one explicit checked terminal
operation. Importers can name the resource and invoke public acquisition,
retained edit and terminal take operations. The representation stays private;
its identity is the declaring module plus resource name, not its physical Core
type. Two aliases of one module identify the same resource. Separate modules
with equal storage identify different resources.

The source API must distinguish these Surface-only operations from host entries,
record resource names and edit/take access, and leave existing closed APIs
unchanged. No exported resource may infer a terminal action from a name or a
resource bit. The selected finalizer must consume its sole owner on both exits;
a release-on-empty operation is insufficient. An explicit checked finalizer may
remain private: generated trap cleanup may call it, while importers may not.

Only the resource's defining module may bind Core operations over it. An
importer must not regain construction or terminal access by repeating an
explicit or implicit Core prototype against the imported resource. This applies
to acquire, edit and take, public and private declarations. Ordinary Surface
wrappers can use their declared retained input and call public operations.
Core's successful forgery on `d5527443` is a required regression witness, not an
accepted library capability. `2f366d72` corrects that boundary.

The existing synchronous custody limits remain: one owner per operation, at
most two simultaneously acquired owners, innermost-first consumption, explicit
ordinary cleanup, retained owner on edit refusal, and no owner-bearing native
entry. Public Surface helper bodies may retain one owner; they cannot acquire
extra owners, return owners, or consume a retained input. No dependency anchors,
phase-indexed transfers, pending-operation drop, borrowing, new runtime or
foreign provider grant is added.

Check source refusal neighbors for: private type leakage, missing explicit
finalizer, nonterminal finalizer, wrong-module substitution, second release,
ordinary-exit leak, cast/copy construction, private operation access, redeclared foreign-resource bindings, inferred owner
parameters bypassing explicit access or helper arity, public
scalar-only Core prototype exposure, and attempted host export of every
resource-bearing operation. Require positive same-module aliases and private
finalizer trap cleanup; reject-all admission cannot pass.

Run the original 32 vector allocation cases through shared library source in
both call modes, including exact refusal/counter/cleanup observations. Check a
separate caller using a public edit helper with a private finalizer and a guard
that can trap. Compare actual Surface -> Core admission -> Reference -> native
outputs under Clang and GCC, including sanitizer execution. Preserve admitted
wrong-policy controls and distinguish harness errors from intended rejections.
The peer's additional client evidence remains attributed until source,
expectations and execution receipts are independently available and replayed.

Count complete libraries once per workload and all clients, using both retained
tokenizers. Keep the one-client cost increase, alternative direct Core controls,
closure sizes and omitted whole-agent costs visible. A reusable interface is
not evidence of a 2x saving, faster execution or a smaller deployment.
