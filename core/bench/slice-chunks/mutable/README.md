# Mutable slice chunks

The four constructors walk the initialized elements of a buffer in place. `slice_chunks_mut` and `slice_rchunks_mut` include the final short chunk. The exact variants keep the short suffix or prefix for a separate visit. Each iterator reports its exact remaining length and can advance from either end. Width zero returns the input buffer on the ordinary refusal exit. [Library](../../../std/slice_chunks_mut.vive)

Each step lends one original range to `visit_mut_chunk<P,T>`. The visitor's nominal policy selects a checked implementation. The step advances even if the visitor edits an element and then refuses. Exhaustion returns the same iterator without calling the visitor. Closing early returns the whole buffer with completed edits. Visiting the exact remainder consumes the iterator and returns the buffer on either outcome, even for an empty remainder. Rust can keep multiple yielded mutable slices alive. Vive lends each range for one call.

## Behavior

The word receiver compares every step, remaining length, callback count and final word with Rust 1.88. On compiler source `b70fc924`, optimized native code and the fatal address/undefined-behavior sanitizer build matched Rust in 6,226 histories. They included 6,658 callbacks, 1,534 histories with visitor refusal, and four physically refused initial allocations. The Reference evaluator also matched 58 histories. The owning-element receiver compared 1,388 histories, 9,708 original releases and 76 physical setup refusals. Reference replay covered 57 of those histories. [Word receiver](check.py) · [Owning receiver](check_owners.py)

Two modules privately define a procedure named `apply`. The declaration query returns both nominal bindings, and the native and Reference runners select the corresponding implementation. A second method accepts two distinct children. Its receiver tries cuts at zero, each interior position, the length, beyond the length and the maximum word. The checker rejects a binding that requests the backing buffer, passing the same child twice, using the parked buffer, and dropping an unfinished iterator. [Bindings](binding.vive) · [Sibling receiver](pair-binding.vive)

## Traversal cost

Callgrind counted x86-64 guest instructions while each program constructed a cursor, reversed every visited chunk and closed the cursor. Exact traversal also reversed the remainder. Setup and the final digest were outside the measured interval. Each Rust and Vive pair produced the same digest. [Measurement program](measure.vive) · [Rust 1.88 comparison](measure.rs) · [Runner](profile.py)

| 65,536 words | Width | Visits | Vive instructions | Rust instructions |
| --- | ---: | --- | ---: | ---: |
| Forward chunks | 1 | Front | 2,097,195 | 1,048,605 |
| Forward chunks | 8 | Front | 663,595 | 507,933 |
| Forward chunks | 8 | Alternating | 671,787 | 532,509 |
| Reverse chunks | 8 | Alternating | 671,787 | 532,509 |
| Forward exact | 127 | Front | 115,176 | 85,745 |
| Reverse exact | 127 | Alternating | 115,692 | 85,485 |
| Forward exact | 1,024 | Alternating | 60,673 | 50,619 |

The same seven geometries were measured at 4,096 words. Width one costs about twice as many instructions as Rust. The gap narrows for the wide exact chunks. Replacing two nested splits with a single checked range in an experimental compiler gave identical instruction counts on all 14 geometries.
