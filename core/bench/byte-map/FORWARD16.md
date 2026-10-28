# Forward two-byte endian maps

The Netpbm decoder calls an ordinary map whose scalar procedure returns the input unchanged. Core elaborates it into two byte loads, shifts and XORs to assemble the sample, followed by the checked mapper and two stores. The native compiler recognizes both 16-bit endian directions from the actual instructions, register identities, successor edges, backedge and result assignment. [Checked map matcher](../../Vive/Values/IdentityMap/Plan.lean)

At the loop header, a counted loop may swap the prefix if both cursors start at zero, the input is an even number of bytes greater than two, the complete output fits and the two ranges are disjoint. It uses fixed-size `memcpy` for unaligned words. The final pair executes the original scalar instructions. They overwrite the private sample and byte temporaries, advance both cursors, and reach the checked result assignment and the caller’s continuation. Short inputs, overlapping internal views, fallible mappers and captured contexts keep their source behavior. [Native emitter](../../Vive/Values/Native.lean)

The Lean results cover the swap instruction’s bit identity, the checked XOR assembly and size bound, the effect of each real successful byte store, and the two ordered stores that make up a pair. A machine theorem proves that, after the real final reset and load, any caller stack and remaining interpreter fuel produce the same result regardless of the two old private temporaries. The proof assumes the witnessed bindings at those operations. A derivation of every history directly from the matcher and formal verification of the C compiler remain open. [Machine proofs](SwapPair.lean)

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
