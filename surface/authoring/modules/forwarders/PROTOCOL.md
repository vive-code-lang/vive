# Closed-contract forwarding screen

Status: **proposal before source sketches and implementation**. The current
language requires explicit public function signatures. This screen does not
change that rule or the paired specs.

The proposed declaration selects one imported public Surface function and binds
zero or more of its scalar parameters to named literal constants. Its exposed
parameters are exactly the unbound formals, in the target's declared order,
with the same names and nominal contracts. Its result contract is identical to
the target's. This is static elaboration to an ordinary forwarding function,
not a callable value, runtime closure, overload search or inferred public body.

## Behavior to preserve

Use the unchanged 192-case shared error-policy workload and its strongest
qualified Core controls in `../outcome-reuse/`. Keep the eight client identities,
their fixed success literals zero through seven, three-input/three-output ABI,
all input guards, ordinary tags, payload ordering and unpublished trap outputs.
Every bound literal must satisfy the selected formal's nominal domain at
checking time. Binding by formal name must never silently become positional.

Only direct imported public functions with closed scalar inputs and a supported
scalar/copyable outcome result are candidates. Public target visibility, all
loaded body checks and acyclic calls remain mandatory. Unknown/duplicate bindings,
nonliteral expressions, missing targets, wrong literal kinds, out-of-domain
constants and a forwarding name conflicting with its result alternative must
reject. Resource/provider graphs, generic functions, dynamic captures and public
outcome inputs stay outside the first experiment.

Bound elaboration work before constructing synthetic forwarding bodies: at most
8,192 total formal/argument positions across forwarding declarations. Alias chains
retain the existing import-depth and acyclic-call limits. Hitting the budget
rejects with S_LIMIT, even when a declaration is unused.

The generated public API must equal the explicit wrapper's API, including
parameter names/order, canonical nominal IDs and result layout. Bound arguments
disappear only from the caller's parameter list; the actual target call still
gets every argument in target declaration order. No guard may disappear from an
unbound input merely because a particular outcome ignores its value.

A target contract change must invalidate or change the derived API rather than
leave a stale copied signature. A private target-body change may preserve that
API but must change the complete source-graph revision. Imports, aliases,
diamonds and relocation preserve their existing identity rules. Source maps
must identify the forwarding declaration and retain the target's own diagnostic
origin. A body editor must refuse a declaration without an editable body; do not
pretend it has a user-authored block. Read-only context must show the actual
declaration and the checked derived contract.

## Controls and accounting

Count one, two and eight complete clients plus the unchanged shared policy.
Compare both keeping the existing `as p` qualifier and importing `policy`
directly. Give the existing explicit Surface wrapper the same direct-import
spelling; do not attribute shorter imports to the proposed declaration. Keep
module names, public names, helper identifiers and literals identical. Count
every source file; keep policy/declaration cost visible. Core gets every
qualified flat/modular/conditional-selection control from the prior study.

Commit source sketches and the counter before measuring both pinned tokenizers.
Compare complete source against the strongest qualified Core at each prefix,
and separately against the best explicit Surface wrapper. Sketches remain
unexecuted regardless of token count. A result below 0.50 on one visible task is
not S3 or whole-agent success; teaching, tool metadata, context, edits and repairs
must be counted separately. Preserve losses at small client counts.

If the gain survives, freeze additional binding/API/context/source-refusal
holdouts before compiler implementation. Require real Surface-to-Core admission,
Reference and native O0/O2/sanitizers under both compilers, both call strategies,
the original 192 cases and an admitted wrong-bound-literal mutation. Existing
ordinary wrappers and resource modules retain their original contracts; no
syntax freeze or broad language-efficiency claim follows.
