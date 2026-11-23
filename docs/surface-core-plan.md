# Surface and Core implementation plan

Baseline: Vive `7c9ec2a67`. The seven Core-backed value facades expose 101
operations. The Surface agent reported 2,530 component tests and exit 0 at that
revision. Vector dedup and resize and the deque consuming iterator are on main.
Deque range drain has six independent histories and 12 Reference observations.

Claude Opus 5.5 reviewed the ordering. The first change restores hashmap
collision coverage, the borrowed iterator gets a typed-map comparison before
public exposure, and held-out evaluation inputs are frozen before the next new
public feature slice. The write/reopen/indexed-read candidate below provides a
single application direction for evaluating a pair result and subsequent
language work. The two deque operations have different ownership transitions,
so their qualification packets remain distinct and can share a native observer.

## 1. Restore collision and cleanup evidence

Surface adds current-placement cases for map entry removal and upsert. Preserve
the historical rows. Verify that the new keys actually collide under the
provider's current placement, record the wrap and displacement, then check
stored pairs and surviving entries after removal and replacement. Preserve the
plain-removal control from `88f316b91`. Ask Core for a supported way to observe
placement if the current test probe needs to grow. Public map order remains
unspecified. For pair-yielding iterator work, prove that each colliding entry
is yielded exactly once when that API is available.

Then qualify [deque range drain](../surface/tests/stdlib/deque-drain/QUALIFIED.md).
Replay the six frozen histories through Surface, Core admission, Reference and
native C at O0 and O2 in both call modes. Independently specify the allocation
and release observations. Check the exact outcome tags and payloads, one initial
allocation attempt, the release of the original backing after every successful
initialization, and zero live blocks at exit. Identify refusal, early cleanup
and ordinary exhaustion separately. The already-claimed deque consuming
iterator qualifies with its own owner.

The [word-map placement probe](../surface/tests/stdlib/hashmap-remove-entry/QUALIFIED.md#placement-correction-2026-11-23)
checks live slots and homes in the production provider. The
[maintained deque replay](../surface/tests/stdlib/deque-drain/QUALIFIED.md#maintained-native-replay-2026-11-23)
adds a partial-drain finish refusal and verifies the release of the original
backing in both native call modes.

## 2. Confirm the borrowed iterator boundary and select a pair transport

Surface's active anchored-iterator work has landed transport declarations,
provider binding and carrier routing. Continue the claimed lexical checks and
lowering. Check that carrier routing preserves existing callers before the new
ownership check is connected. Review the value-facade role against
[typed `std.map`](../core/std/map.md) with Core before landing public syntax,
resolution, cleanup and facade exposure. Name the concrete client requirement
that justifies an additional public path.

Qualify normal iteration, early exit, exhaustion, parent access restoration and
refusals for escape, conflicting access and an incorrect loan origin. Check
ownership and publication on both exits. Re-run the component suite at the
integration revision. Include a provider mismatch rejection alongside valid
composition after removal of the global leaf fence.

Use the application workflow selected below to identify one need for both a
stored key and value. Try typed `std.map` first. If the application needs the
word hashmap, agree with Core on one result and ownership shape for
`drain_next` and `into_next`. Test entry tickets, filter cursors and general
owning sums through their own custody cases when a consumer needs them.

Core owns admission, native ABI and runtime changes. Joint review covers the
exact producer, its physical exits, loan origins and the emitted native
boundary. Record changes to public contracts in the paired references.

## 3. Freeze authoring tasks and agree on the application oracle

Start [the held-out authoring comparison](https://github.com/vive-code-lang/vive/issues/76)
in parallel with qualification. Record the baseline revision and freeze the
independent tasks, graders, equivalent Core and Surface capabilities, model
versions, token counting and budgets before the next new public feature slice.
Follow the [registration protocol](../surface/authoring/acceptance/REGISTRATION.md)
and keep held-out tasks with the evaluation owners until execution. Include
failed attempts and repairs in total cost. Both matched source and complete
agent-task median ratios must be at most 0.50. Also report failure-inclusive
cost per accepted task and task success.

The DefraDB leads jointly own [baseline and oracle agreement](https://github.com/vive-code-lang/vive/issues/25).
Approve the maintained Go and Rust pins, parity corpus, expected behavior and
artifact owners. Then choose one workflow, with write, reopen and indexed read
as the first candidate. Trace the exercised Surface, Core and host paths and
compare actual outcomes and persisted state against the agreed oracle. Use
that workflow to select any pair-result, resource, concurrency or host
connector work. Measure full deployment size and performance on matched
capability bundles. FFmpeg retains its own qualification and performance lane.

## Publication and handoff

Each slice records source and tool revisions, exact commands and exit statuses,
independent expectations, executed profiles and remaining cases. Keep prior
Core, CPU and IEEE results attached to their producing revisions. A native
qualification needs actual native execution. Link the published receipt before
promoting any peer-reported run to independently checked evidence. Check both
Linux and the Windows backing volume before substantial builds on WSL. Publish
narrow commits, then update the owning checkpoint and coordination board.
