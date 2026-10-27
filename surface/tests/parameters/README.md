# Private copyable outcome parameters

This corpus is frozen before implementation. It proposes private, explicitly
typed parameters containing an existing scalar-payload `Result` or named outcome.
A call copies the complete tag and payload before entering the callee; assigning
the parameter cannot mutate the caller's value. Scalar domains and nominal
outcome identity remain exact. Constructors receive the declared parameter's
closed context; no new inference or implicit lifting is introduced.

The finite oracle covers a reusable read/finalizer policy with four ordinary
outcomes, error zero and both error orders; local parameter replacement; nested
calls with contextual constructors; named outcomes with zero, one or two
payloads; scalar overflow inside the callee; and nullary named inputs returning
Bool false. The values are specified independently of the compiler. Both
inlining and shared calls must run through actual Core/reference/native paths.

Public outcome parameters, Core-library outcome parameters, nested/owning
payloads, generic calls and inferred outcome parameters remain outside this
slice. The public word-only entry contract does not change. This is a foundation
for reusable ordinary policy functions, not automatic resource finalization or
a universal cleanup-error wrapper.

Required later integration: call an outcome-accepting helper while an opaque
owner is live, trap inside that helper, and preserve exactly one finalization in
both strategies. Deliberately swap the two copied outcome arguments and alias
parameter storage to the caller; independent results must detect the changes.
Retain the explicit owner-policy client and count cold helper/setup cost.
