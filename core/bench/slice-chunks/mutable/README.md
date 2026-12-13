# Mutable slice chunks

The four constructors walk the initialized elements of a buffer in place. `slice_chunks_mut` and `slice_rchunks_mut` include the final short chunk. The exact variants keep the short suffix or prefix for a separate visit. Read the remaining length with `slice_chunks_mut_len(&iter)?` or `slice_chunks_exact_mut_len(&iter)?`. Each iterator can advance from either end. Width zero returns the input buffer on the ordinary refusal exit. [Library](../../../std/slice_chunks_mut.vive)

Each step lends one original range to `visit_mut_chunk<P,T>`. The visitor's nominal policy selects a checked implementation. The step advances even if the visitor edits an element and then refuses. Exhaustion returns the same iterator without calling the visitor. Closing early returns the whole buffer with completed edits. If you moved a `using` buffer into an exact cursor, [recover it in the same slot](recover.vive) with `data = slice_chunks_exact_mut_close(move iter)?`. Visiting the exact remainder consumes the iterator and returns the buffer on either outcome, even for an empty remainder. Rust can keep multiple yielded mutable slices alive. Vive lends each range for one call.

## Behavior

The word receiver compares every step, remaining length, callback count and final word with Rust 1.88. On compiler source `b70fc924`, optimized native code and the fatal address/undefined-behavior sanitizer build matched Rust in 6,226 histories. They included 6,658 callbacks, 1,534 histories with visitor refusal, and four physically refused initial allocations. The Reference evaluator also matched 58 histories. The owning-element receiver compared 1,388 histories, 9,708 original releases and 76 physical setup refusals. Reference replay covered 57 of those histories. [Word receiver](check.py) · [Owning receiver](check_owners.py)

Two modules privately define a procedure named `apply`. The declaration query returns both nominal bindings, and the native and Reference runners select the corresponding implementation. A second method accepts two distinct children. Its receiver tries cuts at zero, each interior position, the length, beyond the length and the maximum word. The checker rejects a binding that requests the backing buffer, passing the same child twice, using the parked buffer, and dropping an unfinished iterator. [Bindings](binding.vive) · [Sibling receiver](pair-binding.vive)

## Run the word and owner visits

From `core/`, run `lake build vive nativeC` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
lake env python3 bench/slice-chunks/mutable/check.py "$PWD" "$out/words"
lake env python3 bench/slice-chunks/mutable/check_owners.py "$PWD" "$out/owners"
```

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

## First and last chunks

The four endpoint operations accept an existing mutable child and a runtime width. `slice_first_chunk_mut` and `slice_last_chunk_mut` lend one range. The split forms lend both children together in their original order. Width zero visits an empty chunk at the appropriate end. Oversized widths refuse before the visitor runs. A visitor that edits a resident before returning an error keeps that edit. Rust's corresponding methods return references to statically sized arrays. [Implementation](../../../std/slice_chunks_mut.vive)

Source `9c7e250c` matched stock Rust 1.88 on 1,532 endpoint histories using original owning elements, including 76 physical setup refusals, 10,968 releases and 54 interpreted histories. The receiver visits whole and interior children, checks original release order, and can refuse after editing either half. The optimized and fatal sanitizer builds matched Rust on every history. [Vive receiver](owners.vive) · [Rust fixed-width receivers](owners.rs) · [Replay](check_owners.py)

On `d7d9da7b` through compiler `8cb65a78`, reversing an eight-word prefix of 65,536 took 65 guest instructions in Vive and 37 in Rust. Reversing the suffix took 66 and 42. Visiting and reversing both split parts took 57,440 and 49,227 for the first split and 57,448 and 49,226 for the last. Construction and the final full-vector digest were outside the counted region. Rust specializes the width at compile time, while Vive receives a word. [Matched instruction driver](profile.py)
