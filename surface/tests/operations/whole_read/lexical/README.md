# One client, four typed continuations

The [frozen plan](cases.json) is the next independent experiment after the
[staged receivers](../staged/README.md). Complete staged source accounting loses
about 3.8% because three short Surface units still need the full authored Core
driver and adapters. The next implementation must remove that glue, preserving
every observed resource frame.

Start with a structured internal plan, before choosing public notation. It adds
one explicitly declared incoming acknowledgement selected from the checked
`late_ack.notice` formal. Its anchor is the initial call's exact retained slot.
Selection supplies a type contract; it neither constructs a receipt nor executes
the selected operation. Missing names cannot silently create more caller inputs.
The ordinary initial inputs remain distinct from this extra caller-held role.

After `target_first`, the acknowledgement remains live until `late_ack` consumes
it or `on_pending` handles the stale-target path. The four caller handlers are
statically named procedures from Core's independent control. Each takes exactly
its incoming frame. Only after the handler discharges its obligations do the
compatible scalar observations return through an explicit outer `ok` or `err`.
This changes no existing Surface rule that ties an unqualified nested return to
the initial call outcome. The candidate uses the internal plan's explicit exits.

The initial receiver must query the actual provider and handlers, emit one
private Core unit, and execute it against the same independent cases. Preserve
the Core author's live handler-entry observer. A generated unit is not itself
an authoring control: compare against the concise independent Core client and
charge the shared handlers and context to both. Later syntax must expose the
declared incoming role and outcome policy without hiding either obligation.

Before admission, exercise the twelve frozen malformed neighbors, real handler
refusal bodies, provider edits, same-type role swaps and all original policy
controls. Handler code is test-only observation and recovery authority; it does
not become a production resource disposer. Keep initial source refusals intact
until a separately reviewed public profile exists. No stored linear sum, runtime
closure, general multi-exit ABI or physical-I/O guarantee is introduced.

## Internal planner checkpoint

`operation_trees.derive` now accepts explicit additional incoming-role selectors.
It rejects unknown/output formals, extra roots, aliases of existing roles and
incorrect anchors, and counts every extra slot toward the existing frame budget.
The normal Surface parser never supplies these selectors. The frozen twelve
misuses and fresh-provider type changes pass their unit checks; actual-source
and native qualification are next. The companion Core contract is unchanged:
ordinary calls preserve unpassed slots and keep incompatible frames separate.
Core reviewed this isolated representation; shared public specifications remain
with their current owner until a separately qualified admission proposal.
