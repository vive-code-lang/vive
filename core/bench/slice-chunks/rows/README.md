# Indexed chunk rows

The four `as_chunks` and `as_rchunks` operations partition an existing slice without moving or cloning residents. A forward partition leaves a short suffix. A reverse partition leaves a short prefix and numbers the following rows in their original order. A row lookup goes straight to the requested position. Zero width takes the refusal exit. Rust takes a const-generic width, returns array references and panics on zero. [Implementation](../../../std/slice_chunk_rows.vive)

The shared constructor returns a row descriptor tied to the exact source view plus a shared remainder. Call `slice_chunk_rows_len(data, rows)?` to count rows or `slice_chunk_row(data, rows, index)?` to borrow one. The checker rejects using the descriptor with another source. The mutable constructor lends both disjoint regions for one call. Its callback always receives the rows first, then the remainder. Both `chunk_row_count` and `slice_mut_chunk_row` read the shared shape reference. The callback can address a row, repeat an edit or edit the remainder while keeping the source buffer in place. An edit completed before a callback refuses stays in the buffer.

## Run the shared and mutable row checks

From `core/`, run `lake build vive nativeC` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
lake env python3 bench/slice-chunks/rows/check_shared.py "$PWD" "$out/shared"
lake env python3 bench/slice-chunks/mutable/check_owners.py "$PWD" "$out/mutable"
```

Through compiler `8cb65a78`, the shared Rust/release/fatal receivers agreed on all 1,282 complete output frames; the Reference machine reproduced 29. These include invalid intervals, an empty or oversize row, zero width, out-of-range indices and physical buffer denial. The owning mutable receivers matched Rust on 4,308 additional histories, including 20,088 original releases, 228 physical setup refusals and 173 interpreted histories. They exercise nested input slices, first, middle and last rows, repeated edits, and refusal after a row or remainder edit. [Shared receiver](check_shared.py) · [Mutable receiver](../mutable/check_owners.py)

The matched instruction region reads or reverses the middle row plus the remainder. At 65,536 words and width eight, forward shared reads took 101 instructions in Vive and 121 in Rust. Mutable access took 131 and 48. With width 127, the forward shared counts were 682 and 717, and the mutable counts were 329 and 173. The controls compile the Rust array width as a constant. Source `12228590` uses a runtime width in Vive. No elapsed comparison was collected for this operation. [Instruction driver](../mutable/profile.py)
