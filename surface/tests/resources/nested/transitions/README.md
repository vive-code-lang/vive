# Nested transition holdouts

The [client](program.vive) selects `transition` from the
[nested worker](../program.vive). The [provider](library.vive) puts the
inner owner inside `Held` on success. On refusal it leaves the input
occupied and reports a code. The worker installs the corresponding
finalizer before checking that code or doing further work.
Run the [parent replay](../README.md) for both the current and migrated
programs. It checks the [fourteen original histories](cases.json) with
the same two-file observer.

## Historical qualification

These are qualified later independent holdouts for the D29 two-owner implementation. They are not part of the original 42-case freeze.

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

Both transition-arm orders and both call strategies pass the same independent oracle.
Core must reject neither correct order, while Surface must still reject consuming
the outer owner before the selected inner obligation. Ordinary cleanup remains
explicit. Arbitrary Core/native/provider faults, cancellation and borrowed or
paired dependencies remain excluded.

## Replay and evidence

Use `../replay.py --transitions`, then repeat with `--reverse`, for each C compiler.
The ordinary replay arguments and clean-source check are described in the
[parent guide](../README.md). At Surface `04f7550`, Core tools rebuilt at `ffa87a6`
pass 28 reference /84 native observations per order/compiler cohort. Every cohort
also preserves fourteen source refusals, four missing/wrong foreign-module grants
and an admitted mutation that forces transfer success for a retained refusal.
The latter wrongly replaces `Work(0)` with `Clean(5)` and attempts a read; both
value and event oracles detect it despite correct finalization counts.

The [complete record](../../../../../docs/spec/results/surface-nested-transitions.json)
retains all four cohorts. This adds behavior evidence to S-OWNER-006, not a new
compiler feature or contract revision. Native/provider trust and the minimum
2x authoring gate remain unchanged.
