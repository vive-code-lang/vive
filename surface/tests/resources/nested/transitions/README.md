# Nested transition holdouts

These are later independent holdouts for the D29 two-owner implementation;
execution is pending. They are not part of the original 42-case freeze.

The inner `Lease` is either moved into an opaque `Held` wrapper or retained on
refusal under a fresh Surface name. The outer owner stays live throughout.
The wrapper owns the original lease, and its terminal handler unpacks that lease
and calls the existing finalizer. No foreign leaf is added. A refused transition
skips the work operation; it does not erase an operation failure already observed.

Fourteen literal histories cover successful transfer, retained error zero and
upper bounds, all three ordinary causes, selected-owner cleanup before work,
cleanup after a branch join, returned-payload traps, failed generated cleanup,
refused acquisition and invalid entry inputs. Both transition arms consume inner
then outer on continuing paths before a later checked conversion. The existing
two-file observer must report exact events/counts/identity and untouched trap
outputs. A separate checked provider models values and custody only.

Replay the same oracle with both transition-arm orders and both call strategies.
Core must reject neither correct order, while Surface must still reject consuming
the outer owner before the selected inner obligation. Ordinary cleanup remains
explicit. Arbitrary Core/native/provider faults, cancellation and borrowed or
paired dependencies remain excluded.
