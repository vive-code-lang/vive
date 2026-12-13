# Forward endian maps

The two-byte Netpbm map and four- and eight-byte PCM maps use a scalar procedure that returns its input. The ordered loop planner checks the layout read, the checked mapper call, the layout write and both cursor increments after SSA simplification. [Element analysis](../../Vive/Core/Optimize/Loops/Elements.lean)

When both cursors start at zero and the complete element spans fit, C can emit an element-counted loop. An identity map of equal layouts can use a bulk copy on disjoint views. An identity map of opposite byte orders reads and writes each element in its declared layout. An arbitrary mapper executes at its checked call site and retains its refusal behavior. [Ordered lowering](../../Vive/Core/Native/LoopOrdered.lean)

The general lane theorem identifies the mirrored source byte for a store in the opposite byte order. For an explicitly unrolled loop, the two-byte proofs cover the swap instruction’s bit identity, the checked XOR assembly and size bound, the effect of each real successful byte store, and the two ordered stores that make up a pair. A machine theorem proves that, after the real final reset and load, any caller stack and remaining interpreter fuel produce the same result regardless of the two old private temporaries. The proof assumes the witnessed bindings at those operations. A derivation of every history directly from the matcher and formal verification of the C compiler remain open. [Machine proofs](SwapPair.lean)

Source-authored callers hold an owner across the map, write a marker afterward, and either change the returned count or refuse. A separate mapper refuses after the first pair was written. The native tests exercise those cases, refusal to allocate, overlapping internal views and protected page boundaries. The matcher also rejects modified input offsets, cursor strides and early exits. [Vive callers](continuation.vive) · [Reference checks](Continuation.lean) · [Native checks](continuation.py)

From `core/` run the following commands with Lean 4.19.0.

```sh
lake build nativeC
lake env lean bench/byte-map/SwapPair.lean
python3 bench/byte-map/native.py --sanitize
for cc in gcc-13 clang-18
do
  python3 bench/byte-map/continuation.py --core . --cc "$cc" --out "$OUT/$cc"
done
```
