# Appending an original scalar range

`buffer.extend_within buf first stop` moves the initialized length forward after copying the original scalar bits from `[first, stop)` into reserved space. It accepts words, binary32 and binary64. The checker requires exclusive access and rejects owner and record elements, including when the requested range is empty. The native code checks both extents before the first write. The source and tail are disjoint, so the nonempty operation uses one `memcpy`. The Reference success and refusal theorems preserve allocator memory. [Core rule](../../spec/SPEC.md#scalar-buffer-extend) · [Proofs](Semantics.lean) · [Scalar and loan clients](check.py)

The word-vector provider validates the range and reserves once through the same checked token used by the generic clone API. If capacity was already sufficient, it uses `buffer.extend_within`. If reserve grew the backing, it initializes the tail and calls `buffer.copy_within`. Generic element cloning continues through the caller’s token, including partial progress. [Vector source](../../std/vector_extend_within.vive) · [Rust range and ownership checks](../vector-extend-within/README.md)

## Original elapsed comparison

The compiler implementation at `d0692faa` and the library client at `736caa089` ran with the original `904a86cb` vector source on an Intel Xeon Platinum 8573C. The native worker includes range validation, reservation and scalar writes. Setup and final observation occur outside the interval. Each cell used eight admitted alternating pairs across two code layouts. The 40 cells had 832 native process observations and 320 admitted pairs. The source records 930 Rust word histories, 990 allocator denials, 48 Reference executions and independent scalar bit comparisons for all three element types. [Paired elapsed nanoseconds](results/hybrid-elapsed.tsv) · [Instruction counts](results/hybrid-instructions.tsv)

- For a 32,768-word middle range in a 65,536-element vector with spare capacity, the hybrid took 7.49–7.53 µs against 13.23–13.27 µs for the initialized-tail implementation. Paired with Rust instead, Vive took 7.33–7.56 µs and Rust took 7.56–7.59 µs. The respective worker instruction counts were 262,174 for the hybrid, 276,677 for initialized-tail and 262,159 for Rust.
- When the middle range required relocation, the hybrid took 70.23–70.68 µs against 70.23–70.48 µs for initialized-tail. Paired with Rust it took 70.46–70.86 µs against 80.82–81.01 µs. For whole-range relocation, Vive took 137.45–138.11 µs and Rust took 158.35–158.50 µs in their direct pairs.

The production provider and the later public compiler integration have separate source identities. The original elapsed and instruction measurements above remain tied to their original compiler and clients.
