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
misuses and fresh-provider type changes pass their unit checks. The companion Core contract is unchanged:
ordinary calls preserve unpassed slots and keep incompatible frames separate.
Core reviewed this isolated representation; shared public specifications remain
with their current owner until a separately qualified admission proposal.

## Execution at `3ae896b7`

The [retained receiver](../../../../../docs/research/results/operation-lexical-plan.json)
uses actual checked provider queries and emits one private unit. Core's original
independent client is rerun as a control. Each uses the same 20 ordinary and
20 allocation-denied inputs. The generated client also runs four separately
forced handler refusals and the two admitted lifecycle policy controls. Across
these eight variants, Reference records 320 observations and the three native
modes record 960. These are repeated finite inputs across variants, not 320
independent guarantees.

Core's live-handler observer is retained; the generated route changes only its
selected client name to `surface_finish_read`. It records the incoming owners
and phases before handler cleanup. The test-entry [wrapper](wrapper.vive.inc)
adapts the original harness's retained word input to the plan's literal zero;
it is explicit fixture source to charge in later accounting. No private receipt
constructor is called by the generated client. Test provider setup/observation
authority remains test-only.

Handler refusals occur after the original observation and cleanup, then discard
their four scalar results. The caller receives refusal with unchanged host
sentinels. Real duties retained on a handler refusal would instead require their
own continuation or matching outer frame; this fixture does not grant their
automatic disposal. Wrong retirement labeling and writes before receipt
validation remain type-correct but fail the original behavior oracle.

The [public regression replay](../../../../../docs/research/results/operation-lexical-public-regression.json)
preserves actual CLI/context/legacy boundaries, generation and forced-exit native
receivers, and the two original whole-source refusals. Only source/tool pins
changed. Next compare explicit input selectors with a declared incoming-name
list inferred from checked uses, and explicit handler forwarding with the full
two-branch spelling. Freeze source diagnostics and provider-edit expectations
before implementing either parser. No public grammar choice has been made.

Fresh tools at `73085369`, after Core's native instruction-renderer extraction
and mutable-map library merge, reproduce all receipts apart from revision pins.
All eight emitted C files are byte-identical; the
[separate replay](../../../../../docs/research/results/operation-lexical-renderer-replay.json)
retains that comparison without relabeling the original qualification.

```sh
.venv/bin/python surface/tests/operations/whole_read/lexical/check.py \
  --lake PATH --core-tools-built-from REV --artifacts FRESH_DIRECTORY
```
