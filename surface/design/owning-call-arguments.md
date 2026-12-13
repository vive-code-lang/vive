# Pass an owning result to a consuming helper

A caller can pass an owning result directly to a `take` parameter. Arguments evaluate from left to right, and the outer call takes ownership after all of its arguments have finished. An argument that returns an owner creates a caller-owned temporary during that interval. [Module rule](../spec/SPEC.md#s-module-021) · [Complete trace fixture](../tests/modules/owning-call-arguments/sources.py)

```vive
ordered(step(10,left),traced_relay(report,inner),step(30,right))
```

## Follow the temporary through a trap

The initial `report` contains the result of flushing a writer. `traced_relay` takes the report, checks its guard and returns it. `ordered` takes the returned report and passes it to the terminal policy. Each helper records a number on entry, so the native trace identifies exactly which calls started. [Trace expectations](../tests/modules/owning-call-arguments/trace/CASES.json)

| Outcome | Entry trace | Who has the report? |
| --- | --- | --- |
| The first argument traps | `[10]` | The caller still has the original `report` and cleans it up. |
| The relay traps | `[10,20]` | The relay has taken `report` and cleans it up. |
| The last argument traps | `[10,20,30]` | The caller cleans up the temporary returned by the relay. |
| All arguments succeed | `[10,20,30,40]` | `ordered` receives the temporary and settles it. |

The explicit-binding control names all three arguments before calling `ordered`. It checks that nesting preserves their evaluation order and the exact point where cleanup responsibility moves. All three trap cases leave the caller's scalar output untouched.

## How lowering tracks an unnamed value

The checker identifies an owning temporary by its call site and operand position. Lowering registers the returned place for cleanup as soon as evaluation succeeds. At the outer invocation it removes the transferred places from the caller's cleanup stack. When the temporary contains a stored alternative, cleanup follows the active arm. When a match opens a stored alternative or a provider returns directly to an arm, both routes supply [typed fields and their Core places](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Physical.lean). Lowering registers every owner before checking any scalar payload that could trap. [Ownership checker](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Check.lean) · [Lowering](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Lower.lean) · [Stored payload checks](../../docs/research/stored-payload-guard-correction.md)

## Development implementation checkpoint

The first study exercised stored writer outcomes, including nested relays, repeated writer histories and the four entry traces above. The composition fixture also passes a freshly constructed alternative containing two owners to a consuming helper. [Study contract](../tests/modules/owning-call-arguments/CONTRACT.md) · [Pinned qualification](../../docs/research/results/nested-owning-call-arguments-linux-20261117.json) · [Multi-owner example](../tests/modules/composition/entry.vive) · [Original design](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/owning-call-arguments.md)
