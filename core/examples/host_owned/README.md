# Owning Rust values

Use this example to put a Rust value containing a `String` and a `Vec`
into a Vive container, borrow it while it is resident, and move it back to
Rust. The second container shows what Rust receives when an operation
refuses after consuming one of its two inputs.

Follow the [Queue and Pair build recipe](../../tools/host_owned/README.md#standalone-queue-and-pair-example)
from `core/` on x86-64 Linux. It uses `nativeOwn` to generate C workers and
a Rust wrapper against the target provider. The [host program](main.rs) checks
the identity of returned values and counts their drops. Success prints

```text
queue and independent Pair completed; five values dropped
```

## Follow the values

| Rust call | What happens to the values |
| --- | --- |
| `queue.push(value(1))`, then `queue.front()` | The queue owns value 1. `front` lends a shared reference tied to the queue. |
| Move the queue through `Vec<Option<Queue>>`, then `queue.pop()` | The first pop moves value 1 back to Rust, where the caller drops it. The next pop returns `Call::Refused(())`. |
| `Pair::prepare()`, then `pair.fill(value(2), value(3))` | Preparation allocates two cells. Filling them transfers both values to the pair. |
| `pair.fill(value(4), value(5))` with both cells occupied | The worker drops value 4 and returns value 5 in `Call::Refused((second,))`. |
| `pair.take_first()`, then `pair.fill(first, second)` | This time cell 0 is vacant. The worker puts value 2 back before refusing and returning value 5 again. |
| `pair.take_first()`, then drop both returned values and the pair | Rust drops values 2 and 5. Disposing the pair drops value 3. |

In [`pair_fill`](pair.vive), the signature gives `pair` edit access and
takes both offered values. `! second` returns just the second offer on
refusal. The method keeps its receiver, including any value already stored.
The [raw ABI](../../tools/host_owned/PROVIDER.md) distinguishes a refusal
*before* transfer, which returns all inputs.

## Adapt the example

- [owners.vive](owners.vive) declares the opaque `HostValue` and specializes the ordinary deque and pair procedures. Vive can move the value and lend a shared reference. Rust owns its field layout.
- [owners.api](owners.api) selects the public types and maps each method to a procedure and receiver slot. A `-` marks an associated function such as `Pair::prepare`.
- [provider.rs](provider.rs) supplies the value, target size and alignment, and a drop function that cannot unwind. An application needs these from the Rust crate that defines its own type.

This experimental profile requires a nonzero-sized Rust type implementing
`Sized + Unpin + 'static`. The generated controls are `!Sync`. Moving a
control between threads requires a thread-neutral provider and `Send` for
its contained Rust values. See the [export profile](../../tools/host_owned/README.md)
for admission rules and the [provider obligations](../../tools/host_owned/PROVIDER.md)
before binding another type.
