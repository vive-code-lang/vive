# Checked vector capacity

The application vendors the production std.vector module and queries capacity
before and after mutations through the same call-scoped immutable view bridge.
Six independent cases fix empty/reserved capacity, exact reserve growth and
spare retention, live-element shrink floor and refused shrink. The last case
publishes ChangeRefused from the actual Source mutation Err, then checks the
unchanged capacity and drained contents.

The new observer retains the length cohort's raw-output/free-callback schema,
with its exact contraction-aware changes retained in OBSERVER.patch. It copies
min(old,new) bytes during forced relocation and preserves the old allocation on
refusal. Earlier observers remain unchanged. NULL frees differ from released
backing blocks. Capacity queries must add no allocation or mutation.

Sources, manual cases and observer are frozen before execution. INPUTS.json pins
the production module, Core library, runtime, Reference observer and earlier C
observers separately from compiler binaries. Capacity's ordinary Err remains
unexecuted because this getter always succeeds. The mutation refusal is observed.
No performance, binary size, generic/owning element, escaping loan or native
owner-entry result follows. Actual gates belong in QUALIFIED.md after execution.
