# Synchronous resource contract controls

Use these fixtures when a change affects who owns a resource after an operation. Follow one handle through acquisition, use and finalization. On each exit, check which handle is still live, which provider events occurred and whether the caller received a result. The current rules are in the [Surface specification](../../spec/SPEC.md#s-owner-001).

## Choose a fixture

| Behavior under test | Start here | Observation that distinguishes the cases |
| --- | --- | --- |
| Two acquisitions and partial failure | [Paired cursors](pair.vive) | Refusal of the second acquisition closes only the first cursor. Two successful acquisitions close in reverse order. |
| A failing operation followed by a failing finalizer | [Operation and cleanup errors](#operation-and-cleanup-errors) | Both payloads survive in operation order, including zero. |
| Early return or a domain trap | [Early returns and modeled traps](#early-returns-and-modeled-traps) | The finalizer runs once for a live owner. A trap leaves the caller's output untouched. |
| Surface binding or lowering | [One opaque owner](owned/README.md), [private helpers](helpers/README.md), [owner transitions](../transitions/outcomes/README.md) | Check the exact nominal owner on each exit, including the owner returned on refusal. |
| Cleanup inside control flow | [Retained reader loop](loops/README.md), [nested owners](nested/README.md), [iteration-local owners](iteration-local-owners/README.md) | Compare the events at the loop back edge, early exit and final settlement. |
| Uncertain external completion | [Commit ticket](commit-ticket/README.md), [buffered writer](buffered-writer/README.md) | Distinguish release of a local handle from acknowledgement of external work. |

## Replay the Core controls

Run from the repository root with Python 3.11+, the [pinned Core toolchain](../../../core/lean-toolchain) on `PATH` and GCC with AddressSanitizer and UndefinedBehaviorSanitizer. Build the tools once. Each receiver creates its own artifact directory and writes a JSON report. Clang with the matching sanitizer runtimes also works with `--cc clang`.

```sh
./dev build
out=$(mktemp -d)
python3 surface/tests/resources/replay.py --cc gcc --artifacts "$out/pair" --report "$out/pair.json"
python3 surface/tests/resources/cleanup_replay.py --cc gcc --artifacts "$out/cleanup" --report "$out/cleanup.json"
python3 surface/tests/resources/exit_policy_replay.py --cc gcc --artifacts "$out/exit" --report "$out/exit.json"
```

These three clients are handwritten Core. The [Surface owner fixture](owned/README.md) uses the same exit-policy inputs to test source lowering. For the original compiler matrices, failures and later holdouts, see the [recorded experiments](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/resources/README.md).

## Checked reference control

The [paired cursor cases](cases.json) specify outcomes and event order independently. `cursor_try_destroy` may refuse and leave the handle live. `cursor_destroy` consumes the handle even when closing reports an error. The [checked provider](model.py) supplies modeled reads to the Core interpreter. The [native adapter](adapter.c) opens real files, injects failures and records the event sequence. Reversing two closes preserves the returned sum and the leak count, so compare the events as well. [Original observations](../../../docs/spec/results/surface-resources.json)

## Operation and cleanup errors

The [eight cases](cleanup-policy.json) cover read failure, close failure, both and success. The [Core client](cleanup-policy.vive) returns the tag, two payload words, a modeled event trace and a finalization count. `ReadAndCleanup` carries the read error first and the close error second. The tag determines success because zero is also a valid error payload. Both the reference and native paths use a modeled provider for this control. [Original observations](../../../docs/spec/results/surface-cleanup-policy.json)

## Early returns and modeled traps

The [thirteen cases](exit-policy.json) put the trap before acquisition, after acquisition or after a read. Before acquisition there is no handle to finalize. Once acquired, the owner must be finalized before the trap propagates. Read the [native event trace](exit-policy-adapter.c) to see a close error during cleanup, and check that all three output sentinels survive the trap. The [reference model](exit_policy_model.py) exercises the same client with a finite provider. [Original observations](../../../docs/spec/results/surface-resource-exits.json)

## Pure scalar sites with ordinary duty lists

Use the [ordinary-list qualification](ordinary-duty-matches/QUALIFIED.md) for a match with two or three owners. Its eight histories place success and traps before and after partial settlement. The file observer records which duties remain and their finalization order.
