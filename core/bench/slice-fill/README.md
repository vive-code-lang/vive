# Filling a slice

`slice_fill_with(move vec, first, stop)?` takes the vector and validates its half-open interval. `slice_fill_remaining(&scan)?` reads the remaining count through a shared view. A producer can supply each replacement before receiving the old element for settlement. A clone fill keeps the seed inside the cursor. At each nonfinal destination `slice_fill_seed(&visit)?` lends it to the caller's `clone_from` operation. The last destination receives the original seed. An empty fill returns the unused seed. Cancelling returns the current vector and seed, with each unvisited destination intact. [Library operations](../../std/slice_fill.vive) · [Rust 1.88 implementation](https://github.com/rust-lang/rust/blob/1.88.0/library/core/src/slice/specialize.rs)

The [word client](words.vive) fills an interval in place. The
[owner client](owners.vive) either generates replacements or lends
the seed to [`assign_item`](item.vive) for each resident. If an
assignment fails, it puts the resident back before cancelling the cursor.

On the `e6af1622` compiler, Rust agreed with 291 word cases and 1,305 owner cases. The native observer checked the original vector allocation, each destination's allocation identity, and all 8,369 owner releases. The corpus includes custom `clone_from` implementations that reuse or replace their destination, interrupted generators, allocator refusal, empty slices, and full-width invalid bounds. Three malformed clients were rejected at checking and export. The Reference proofs describe transfer of the original, replacement into its vacancy, and closure with the untouched suffix. [Rust oracle](stock.rs) · [Native and Reference checks](check.py) · [Transfer proofs](Fill.lean)

At 65,536 words, filling the full range took 28,696 instructions in Vive, 28,705 in Clang++, and 28,708 in Rust. Generating fresh owners took 10,158,270, 11,862,193 and 11,337,908 respectively. Reusing an existing owner's allocation took 1,835,339, 393,572 and 590,164. The Vive owner client checks a cancellation count and selects a clone strategy at runtime. The native comparison programs specialize the strategy and measure successfully completed fills. These are instruction counts inside the fill operation. [All counts](results/native-fill.tsv)

From a built `core/` checkout, check the transfer proofs, then run the [native comparison](check.py).

```sh
lake env lean bench/slice-fill/Fill.lean
python3 bench/slice-fill/check.py . "$(mktemp -d)/fill"
```

The comparison requires Rust 1.88.0 and a C compiler with address and undefined-behavior sanitizers. Set `RUSTC` and `CC` to select them. It compares the original workers with a second build that records the backing and each payload before and after the fill. For visiting and replacing a single element, see the [resident visitor checks](../slice-edit/README.md).
