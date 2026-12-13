# Internal nested-operation plan

This record describes pre-1.0 experiments. See the [typed settlement client and replay](../README.md) for current instructions.

This corpus precedes the planner. Its client acknowledges a late duty, attempts
to recycle the identity and closes a reusable identity. The independently
qualified [settlement receivers](../README.md) supply expected behavior; their
cases, observation code and provider mutation expectations stay unchanged.

The proposed tree has explicit calls, word initialization, scalar/buffer disposal
and complete returns. Each child binds every checked formal and writes both
ordinary continuations. A call ends its sequence; no implicit fallthrough or
opaque cleanup is inferred. Unrelated live duties remain live across calls.

All calls retain the same exact root. A private unit has one stable frame slot
per name, with a fixed type and anchor. Reusing a name on mutually exclusive
paths refers to that same slot; it does not create a new resource identity or
authorize construction. A live output cannot be overwritten by a call. Every
leaf of an outer exit must return the same complete frame membership. Return
lists assert membership, while formal order follows entry positions and then
first local introduction. The generation holdout deliberately reverses one
return list to catch accidental result reordering.

`cases.json` freezes the two trees, their expected boundaries and 28 malformed
neighbors. Additional holdouts cover evolving provider duties, output occupancy,
exact anchors, ordering, stale queries and finite planning budgets. Native checks
must run the generated unit through both unchanged receivers and detect all
previous admitted policy mutations. The generation observer remains test-only
authority inside the copied provider, with its cost disclosed separately.

This is an internal representation experiment. Public Surface grammar and
admission remain unchanged, and Core's five-exit parallel construct is a separate
profile. The paid authoring cohort remains stopped. No token saving is inferred
from this JSON representation.

## Qualified implementation

The corpus is frozen at `dfa8394a`; the planner is `21c22462`, with the query
invocation corrected at `6ea6e1ee`. At that clean source and matching Core tools,
the generated [settlement record](../../../../../docs/spec/results/surface-nested-operation-runtime.json)
passes six Reference/36 native observations and 12/12 policy observations. The
[generation record](../../../../../docs/spec/results/surface-nested-operation-generation.json)
passes eight Reference/48 native and 24/24 policy observations. Real allocation
denial and fatal ASan/UBSan are included. Every observation matches the actual
[replayed hand controls](../../../../../docs/spec/results/surface-nested-operation-controls.json).
The first harness invocation rejected an incorrect CLI option before Core ran;
none of those incomplete attempts is counted as qualification.

Run the original receiver with `--planned`, adding `--generation` for the second
profile. Each variant queries its provider afresh through `surface/vive core-api`
before deriving the tree. The private bridge changes only its called entry name;
the input cases, driver behavior, native observer and policy expectations are
unchanged. Strict evidence checks validate query commands and literal contract
facts separately from the planner, and reject forged or missing observations.

## Design review and remaining gates

A read-only Claude Opus 5.5 max-effort review examined the proposed design and
earlier flat planner. Its recommendations are inputs to this experiment, not
an independent implementation proof. The tree already checks identity-equal
exit membership, all callee roles, vacant outputs, unique labels, name collisions
and bounded recursion. Both hand controls remain necessary: they exercise
different arrangements of live words around calls.

The internal frame deliberately uses function-wide slots with fixed type and
anchor. Assigning another valid value to a vacant slot does not assert equality
of resource instances. Core remains responsible for admitting that movement.
Forbidding all repeated initialization or inventing implicit lexical merges
would be new policies; neither is adopted as public syntax. Explicit declared
results remain an alternative to compare before choosing that syntax.

One query supplies the complete provider namespace for a tree; plans never mix
independent libraries by nominal spelling. Queries grant neither constructors
nor effects, and emitted code still needs full Core admission. No extra interface
digest or custom source hash is introduced. These restrictions leave the public
VC-006/VC-012/VC-013 contracts and both D55 specifications unchanged.

The independently frozen `continuations.json` now drives forced ordinary-refusal
exits for the terminal and test observer. Source/tools `e5767a16` pass 60 Reference
and 360 native observations across both clients, including explicit leak checks
and denied allocation. Two wrong refusal-only handlers are detected in 14/14
Reference/native observations. The [complete record](../../../../../docs/spec/results/surface-nested-operation-refusals.json)
retains all commands; the original observation files remain unchanged. Run
`continuations.py` with `--lake`, `--core-tools-built-from` and `--artifacts`.

The observer's two declared word-producing exits are distinct from a physical
read failure. Core review also identifies an existing ambient-duty positive:
`core/bench/resource/owned-read/harness.vive.inc` retains LateAck while the private
decoder uses its root. Cross-reactor, equal-empty-sibling and unsettled-drop
neighbors preserve the corresponding refusals. That private decoder is test
adapter authority, not a new Surface constructor grant.

Next reproduce the ambient-duty boundary through a public read-only test helper
and actual provider signature edits. Public-source diagnostics, alternate result
declarations and complete authoring costs remain gates before public nesting.
