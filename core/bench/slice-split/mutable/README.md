# Mutable predicate splits

The iterator owns its buffer and predicate. Unbounded `slice_split_mut` and `slice_rsplit_mut` can visit from either end. `slice_split_inclusive_mut` includes the separator in the preceding piece. The bounded `slice_splitn_mut` and `slice_rsplitn_mut` expose only forward stepping in their chosen direction. Closing any iterator returns both the original buffer and the predicate. [Implementation](../../../std/slice_split_mut.vive)

Each step asks `split_mut_separator<P,T>` about borrowed elements in visit order. The predicate can update its own state. A successful search lends the selected range to `visit_mut_chunk<V,T>` for one synchronous call. The visitor can edit the original residents. Its refusal advances past that piece and preserves completed edits. Rust allows a caller to keep several yielded mutable borrows alive.

Exclusive splitting yields an empty piece on empty input or after a trailing separator. Inclusive splitting yields none on empty input and never emits a trailing empty piece. Its reverse search skips the last element, which already belongs to the returned suffix. A bounded split with limit zero visits nothing. With one piece left, it returns the unread interval without invoking the predicate. An ordinary predicate refusal retains the interval and the predicate's state. In a bounded split it spends an attempt. These histories replay the same search order as Rust 1.88 when its predicate panics and the caller catches the panic.

The Lean range proof shows that a successful separator search yields a piece disjoint from the unread interval. It accounts for the omitted separator in an exclusive split and proves the unread interval shrinks for both directions, including reverse inclusive splitting. [Range arithmetic](Bounds.lean)

## Rust and ownership receivers

The word receiver compares every predicate argument, every visited element before its edit, every step outcome, and every final element with Rust. Optimized C and fatal ASan/UBSan matched all 3,754 histories. They included 11,255 predicate calls, 6,423 visitor calls, 426 predicate refusals, 345 visitor refusals and 30 physical setup refusals. The Vive Reference evaluator matched 65 complete frames. Neither the checker nor the native exporter accepts reverse stepping on a bounded iterator. [Word receiver](check.py) · [Rust operations](stock.rs)

The owning receiver puts an independently allocated owner in each resident, in the predicate, and in the visitor. The predicate reads original residents through a shared reference. The visitor reverses a piece and exchanges its first resident with its spare. Closing early, refusing a predicate, refusing after an exchange and denying setup all preserve the outstanding release duties. Rust and both native builds agreed on the physical sequence of all 6,035 original releases across 866 histories, including 105 setup refusals. Reference also checked 46 histories. [Owning receiver](check_owners.py)

## Run the word and owner checks

From `core/`, run `lake build vive nativeC` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
lake env python3 bench/slice-split/mutable/check.py "$PWD" "$out/words"
lake env python3 bench/slice-split/mutable/check_owners.py "$PWD" "$out/owners"
```

## Traversal cost

The measured region constructs the cursor, asks the predicate about each candidate, reverses the yielded pieces and closes the cursor. Input initialization and the final digest are outside the region. The digest includes predicate count, visit count and every final word. The Rust and Vive values matched on all 18 cells at 4,096 and 65,536 words. [Vive workload](measure.vive) · [Rust workload](measure.rs) · [Callgrind runner](profile.py)

| 65,536 words | Direction | Vive instructions | Rust instructions |
| --- | --- | ---: | ---: |
| Every word separates | Forward | 6,488,211 | 2,293,810 |
| Every eighth word separates | Forward | 1,597,587 | 1,105,970 |
| Every eighth word separates | Alternating ends | 1,695,884 | 1,044,552 |
| Every 128th word separates | Reverse, alternating ends | 543,394 | 620,348 |
| Inclusive, every eighth word separates | Forward | 1,466,446 | 1,040,414 |
| Inclusive, every eighth word separates | Alternating ends | 1,564,724 | 1,077,268 |
| No separators | Forward | 385,195 | 639,047 |
| Limit one, every eighth word separates | Forward | 57,409 | 49,207 |
| Limit seven, every eighth word separates | Reverse | 58,288 | 49,859 |

Selecting the scan direction once reduced dense traversal from 7,143,578 to 6,488,211 instructions and the no-separator case from 516,280 to 385,195. Probing the original buffer directly improved the dense case further, to 5,505,150, but raised the no-separator case to 581,781. The library keeps one shared view for the scan and releases it before calling the mutable visitor.

## One-sided mutable ranges

`slice_take_mut` opens a cursor on an owned buffer. `slice_take_mut_range` can restrict it to an interior interval. Read its remaining length with `slice_take_mut_len(cursor)?`. `slice_split_off_mut` accepts a prefix, inclusive prefix, or suffix relative to the current remainder. Out-of-bounds input preserves the interval. Both `..0` and `len..` yield an empty mutable group. A visitor refusal still consumes a valid selection and keeps edits it already made. The first and last operations lend the selected resident to the ordinary typed item editor. Closing returns the original buffer and the absolute bounds of its remainder. Rust also allows a returned mutable reference to remain live while taking more elements. [Implementation](../../../std/slice_take_mut.vive) · [Cut and overflow proof](Bounds.lean)

On compiler `8cb65a78`, Rust 1.88, native release and fatal sanitizer builds agreed on 2,404 word histories and 710 histories of allocated residents. The word cases include mixed ends, inclusive overflow, empty selections, invalid starting windows and visitor refusal. The owning cases observed 3,365 original releases, including 105 refused setups. Reference checked 35 word and 40 owning cases for these operations. [Word receiver](check.py) · [Owning receiver](check_owners.py)

These counts are Callgrind guest instructions for a 65,536-word buffer. The region constructs the cursor, takes ranges or edits endpoint residents and closes. Input construction and output validation are outside the region. [Reproduce the comparison with `--edges`](profile.py)

| Operations | Vive | Rust |
| --- | ---: | ---: |
| Take one eight-word prefix | 99 | 94 |
| Take one eight-word suffix | 102 | 95 |
| Take eight-word prefixes to exhaustion | 565,280 | 524,315 |
| Edit all first residents | 1,310,752 | 1,179,675 |
| Edit all last residents | 1,245,216 | 1,114,139 |
| Alternate first and last | 1,212,448 | 1,146,907 |
