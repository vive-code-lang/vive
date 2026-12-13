# Take a reader and return it in a named outcome

A reader can hand ownership back in each alternative of a single result. The caller passes `h` to `step_reader` with `take`. After the call, the selected arm binds the returned reader as `next`. All subsequent operations must use `next`, even when the provider returned the same underlying handle. [Transition source](../tests/resources/iteration-local-transitions/sources.py) · [Ownership rule](../spec/SPEC.md#s-owner-015)

```vive
sum Step { Data(Reader,Byte), End(Reader), Fault(Reader,Code) }
open_reader(index:Count)->Result[Reader,Code] = iteration_open;
step_reader(take reader:Reader,kind:Kind)->Step = iteration_step;
```

## Who closes the reader?

| Point in the loop | Responsible binding |
| --- | --- |
| Evaluating `kind_for(i,mode)` in `step_reader(h,kind_for(i,mode))` | The caller still owns `h`. A trap in the argument closes `h`. |
| `Data(next,value)` | The caller adds the byte to the total and closes `next` before continuing. |
| `End(next)` | The caller closes `next` before breaking. The fixture uses an explicit selector to simulate end of input. |
| `Fault(next,code)` | The caller closes `next` before returning the read error. |

The provider puts all three alternatives into a stored Core variant on its success exit. Even `Fault` carries a reader. On opening the variant, lowering registers the selected owner for cleanup before checking its scalar fields. A provider returning 256 for `Byte` (`0..255`) or 64 for `Code` (`0..63`) therefore triggers cleanup of `next`. The native wrapper leaves the output words untouched. [Lowering](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Ownership/Lower.lean) · [Malformed payload cases](../tests/resources/iteration-local-transitions/QUALIFIED.md)

## Check the producer's mapping

The mapping belongs to the provider used by this call. Another provider returning the same Surface type can map its alternatives onto separate Core exits. The compiler needs the actual provider's checked mapping to locate the selected owner. The [phase loop](private-phase-loops.md) uses both forms in one body. [Provider exit mapping](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Provider/Signatures.lean) · [Producer tests](../tests/component/test_iteration_local_transitions.py)

The original study ran six ordinary and two malformed histories through the counted and unrolled forms. Its while form reached Core admission. Separate tests exercise split providers and a second producer sharing the result type. [Original cases](../tests/resources/iteration-local-transitions/CONTRACT.md) · [Qualification and attempts](../tests/resources/iteration-local-transitions/QUALIFIED.md) · [Later adoptions](../tests/resources/iteration-local-transitions/ADOPTION.json) · [Original design](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/iteration-local-transitions.md)
