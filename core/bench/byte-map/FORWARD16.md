# Forward endian maps

Netpbm calls a two-byte map and PCM calls four- and eight-byte maps. All three use an ordinary scalar procedure that returns its input unchanged. The native compiler checks the actual loads, lane shifts, stores, register identities, successor edges and result assignment in either byte order. [Checked map matcher](../../Vive/Values/IdentityMap/Plan.lean)

At the loop header, both cursors must start at zero. The input must contain at least two complete words, the output must fit, and the two ranges must be disjoint. The native loop uses the ordinary byte-layout reader and writer, which support unaligned words. It leaves the final word to the original instructions so the private temporaries, cursors and result reach their original continuation. Other paths retain the scalar loop. [Native worker](../../Vive/Values/Native/WorkerBody.lean)

The general lane theorem identifies the mirrored source byte for a store in the opposite byte order. The two-byte proofs cover the swap instruction’s bit identity, the checked XOR assembly and size bound, the effect of each real successful byte store, and the two ordered stores that make up a pair. A machine theorem proves that, after the real final reset and load, any caller stack and remaining interpreter fuel produce the same result regardless of the two old private temporaries. The proof assumes the witnessed bindings at those operations. A derivation of every history directly from the matcher and formal verification of the C compiler remain open. [Machine proofs](SwapPair.lean)

Source-authored callers hold an owner across the map, write a marker afterward, and either change the returned count or refuse. A separate mapper refuses after the first pair was written. The native tests exercise those cases, refusal to allocate, overlapping internal views and protected page boundaries. The matcher also rejects modified input offsets, lane shifts and early exits. [Vive callers](continuation.vive) · [Reference checks](Continuation.lean) · [Native checks](continuation.py)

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
