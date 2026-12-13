# Open and close a resource on each iteration

A loop can open a fresh resource on each iteration. The checker compares the live owners at the loop header with those at each back edge, `continue` and `break`. A handle acquired in the body must leave the local owner set before control takes one of those edges. An owner already live on entry still belongs in that set. In a nested loop each header has its own entry state. [Ownership rule](../spec/SPEC.md#s-owner-013) · [Nested loop](../tests/resources/iteration-local-owners/nested-body.vive)

## Follow one reader

The example calls `open_reader(i)` and matches its result. `Err(code)` ends the function immediately. `Ok(h)` creates an obligation to close `h`. The signatures explain how long that obligation lasts. [Reader declarations and loop bodies](../tests/resources/iteration-local-owners/sources.py)

```vive
resource Reader using close_reader;
open_reader(index:Count)->Result[Reader,Code] = iteration_open;
read_reader(edit reader:Reader)->Result[Byte,Code] = iteration_read;
close_reader(take reader:Reader)->Result[Done,Code] = iteration_close;
```

| Where control leaves the body | What happens to the handle |
| --- | --- |
| `read_reader(h)` returns an error | `edit` leaves `h` live. The program calls `close_reader(h)` and returns the read error. |
| `close_reader(h)` returns an error | `take` has consumed `h`. The program returns the close error if the read succeeded. |
| Both operations succeed | After closing `h`, the body can continue, break, return the total or reach the next iteration. |
| A domain check traps | Before the close, the generated cleanup calls `close_reader`. After the close, cleanup has no remaining handle. A trap leaves the caller's outputs untouched. |

For a different error policy, the [named report](iteration-local-outcomes.md) preserves both read and close failures. When an operation consumes the handle and returns one in its result, follow the [stored transition](iteration-local-transitions.md).

## Development implementation

The checker compares ownership states at loop transfers. The lowering pass tracks the live place for trap cleanup and removes it when a call takes it. The component tests cover counted, while, unrolled and nested bodies. [Checker](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Check.lean) · [Lowering](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Lower.lean) · [Loop tests](../tests/component/test_iteration_local_owners.py)

The first study exercised a single private reader in an outermost body across nine scripted histories. Its native observer recorded the sequence of opens, reads and closes for successive handles. Its reference provider checked returned words and outstanding ownership. The receipt records each run and correction at its own revision. [Independent cases](../tests/resources/iteration-local-owners/CASES.json) · [Qualification](../../docs/research/results/iteration-local-owners-linux-20261117.json) · [Original design](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/iteration-local-owners.md)
