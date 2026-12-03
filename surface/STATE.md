# Resume Surface work

Start with the task you are picking up. The [Surface plan](PLAN.md) tracks
language milestones. The [joint plan](../docs/surface-core-plan.md) identifies
decisions that need both teams. For an interrupted experiment, read its
[handover](../HANDOVER.md) and the [checkpoint history](history/README.md) to
find the last producing revision and the next observation the owner needs.

## Find the right starting point

| Work to resume | Start with |
| --- | --- |
| A change to accepted source | Find the rule in the [Surface specification](spec/SPEC.md) and the corresponding [Core rule](../core/spec/SPEC.md). Check the [edition changes](../docs/spec/CHANGES.md) for earlier restrictions that the rule supersedes. |
| A change to lowering or a native export | Identify the selected entry, its input modes and both ordinary exits with the [interface guide](CORE_INTERFACE.md). The [declaration queries](../core/design/checked-declarations.md) expose the checked call and proof coverage for that entry. |
| A collection operation | Find the public declaration in the [Surface value modules](std/README.md) or [typed library](../core/std/README.md). For a change to iteration, use the [borrowed deque replay](tests/stdlib/deque-iter/NATIVE.md) to check parent access and cleanup. The [private word-map experiment](tests/stdlib/hashmap-pair/QUALIFIED.md) records a separate pair-returning interface. |
| A traversal callback | The [serial traversal](tests/libraries/scoped-byte-traversal/README.md) stops after an error. The [Rust traversal with a Surface callback](tests/libraries/scoped-traversal-bridge/README.md) continues visiting slots and records each refusal. Identify which behavior the client needs before proposing a public binding. |
| An authoring study | Use the [acceptance protocol](authoring/acceptance/README.md) to recover the roster, graders and cost accounting. The [token guide](TOKENS.md) records which comparisons used published tasks. |
| A DefraDB comparison | Start from the [indexed reopen history](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/tests/upstream/INDEXED-REOPEN.md). Identify the engine and store, then check which reads, postings and process exits the receipt covers. |

## Reproduce the last observation

1. From the repository root, run `git rev-parse HEAD`. Find the source revision,
   tool revision, inputs and command in the owning test guide. Use the
   [artifact guide](../docs/artifacts/README.md) to restore retained inputs.
   For a historical replay, use its recorded revisions. For a change on
   `main`, use tools built for the checkout under test.
2. Choose the [focused check](TESTING.md) that exercises the changed behavior.
   For a lowering change, follow the same input through admission, Reference
   and the affected native caller. Compare each observed result with the
   independent expectation. Record the process exit at each stage, including
   the expected exit for a refusal.
3. Put the result beside the test. If work remains, update the owning plan or
   handover with the unresolved question and the command that will answer it.
   Follow the [coordination protocol](../docs/agent-coordination.md) for a
   shared interface and the [paired review](../docs/spec/README.md) for a
   language change.

The [machine checkpoint](PROGRESS.json) links the owning guides, paired
edition and reviewed Core revision. Its history index identifies the exact
snapshot for each retired field. The [preceding recovery
guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/STATE.md)
records the earlier collection deliveries and component runs.
