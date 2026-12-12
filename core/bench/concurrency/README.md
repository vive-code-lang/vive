# Testing concurrent Core programs

When a queue refuses a send, the sender still owns the payload. When a worker finishes, its scope can still owe the caller a file. These fixtures follow the same value across each handoff. For application code, start with the [synchronization library](../../std/sync.md).

## Follow one worker through a join

From `core/`, use the [pinned toolchain](../../README.md#try-it) and a C compiler with pthread support. The following check runs on Linux.

```sh
lake build vive nativeC
python3 bench/concurrency/task-observations/check.py --cc gcc
```

The [client](task-observations/client.vive) starts workers in two scopes. An observation identifies one child in its original scope. Discarding the observation leaves the scope responsible for joining the worker. The [provider](task-observations/host.c) tracks the joins, including a retry after an injected refusal. The runner reports source checks, missing grants, native histories and joined workers. Pass `--output DIRECTORY` to keep its diagnostics and generated C. [Task observations](task-observations/README.md)

## Does a full-width traversal index wrap?

The [width-one selector proof](TraversalWords.lean) compares the exact
`Bin.eval` word operations to the natural-number [Plan](../../Vive/ScopedTraversal.lean).
For every `UInt64` length, shifting right by one yields the Plan's midpoint,
including lengths with the high bit set. Subtracting that midpoint yields
the right extent. Within either checked subrange, adding the local offset to
the base produces the original index without wrap; advancing the cursor by
one is also exact, even at the last visit. The strict visit bound matters:
an exhausted cursor is not another visit.

From `core/`, run `lake build +Vive.Core.IR.Word +Vive.ScopedTraversal` and
`lake env lean bench/concurrency/TraversalWords.lean`. This is an arithmetic
refinement for the one-join experiment, not a proof that a frontend emits
these operations or that a native worker visited a particular cell.

## Choose a fixture by the handoff

| Question | Fixture |
| --- | --- |
| What happens when the last observer discards a child’s open file? | [Linear results](linear-results/README.md) transfers the duty to collect or close the file to a recovery object. |
| Where does each worker publish its result? | [Task-group destinations](destinations/README.md) compares queue implementations and checks collection order. Its clock includes worker startup and join. |
| Who owns a message after a failed send or cancellation? | [Owned channels](owned-channel/README.md) exercises transfer, queue closure and cancellation with a native provider. |
| Can the receiver close a file opened by the sender? | [Mobile buffers](mobile-buffer/README.md) follows actual file descriptors and Rust cursors through a capacity-one queue. |
| How does the receiver know the type of the next payload? | [Typed sessions](typed-wire/README.md) changes payload type between sends and delegates a receiver to another worker. [Transfer cost](typed-wire/cost/README.md) measures the native path. |
| Can either peer select a different continuation? | [Binary choice](wire-choice/README.md) exercises a branch with an owned payload. [Duplex dialogue](duplex-session/README.md) sends a cursor out and receives it back. |
| Can a set of workers all wait forever? | [Finite channel networks](network-effects/README.md) checks whether a transfer can proceed in each reachable unfinished state under its queue and endpoint assumptions. |

A source check establishes which transfers the compiler admits. A native replay observes particular schedules and provider behavior. For a progress claim, read the corresponding Lean model’s assumptions about open endpoints and scheduling. For a socket that the kernel interrupts mid-read, use the [Linux stream probe](../socket/README.md).
