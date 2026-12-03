# Paired mutable range borrowing

`slice_get_disjoint_mut` lends two half-open ranges of an existing mutable child. The inclusive and single-index forms use the same checked constructor. Both children are passed in the caller's order. Invalid bounds or overlap refuse before running the visitor. Empty ranges can touch a neighbor's start or end. An empty range strictly inside a nonempty neighbor overlaps it. The visitor can edit either original range, and edits already made stay visible on refusal. Rust's `get_disjoint_mut` accepts an array of arbitrary const length, returns references and distinguishes bounds from overlap. These Vive procedures lend a pair for the duration of one call. [Library](../../std/slice_disjoint_mut.vive)

The compiler lowers `ranges.call f parent a b c d ...` into a checked grant of `[a,b)` and `[c,d)`. For an existing child the four endpoints are relative to that child. Both ends must lie within the parent and either `b ≤ c` or `d ≤ a` must hold. The compiler gives each accepted child its precise window within the parked buffer. A live view of a separate sibling can cross the grant. An overlapping view or a callback that loses a child fails checking and export. [Positive sibling receiver](../../examples/checked-range-pairs/borrowed-sibling.vive) · [Overlap receiver](../../examples/checked-range-pairs/overlapping-view.vive) · [Parent bounds and separation proof](Bounds.lean)

## Run the paired range checks

From `core/`, run `lake build vive nativeC` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
lake env python3 bench/slice-disjoint/check.py "$PWD" "$out/owners"
lake env python3 bench/slice-disjoint/check_controls.py "$PWD" "$out/admission"
```

The frozen-sibling integration `0e200116` passed 5,662 complete Rust 1.88 histories through optimized and fatal ASan/UBSan builds. There were 223 successful visits, 72 interrupted visits, 5,295 declined pairs and 72 physical setup refusals. Element identity and drop order matched on all 29,667 releases, and the Reference machine reproduced 93 histories. Both of the independently compiled prior split and borrowed-clone fixtures produced identical C with and without the new constructor. [Ownership receiver](check.py) · [Checker, Reference and export boundaries](check_controls.py)

Callgrind on the same integration compared 24 full-result rows, across 4,096 and 65,536 words. At 65,536, reversing two separated eight-word ranges took 156 instructions in Vive and 132 in Rust. Using the same relative ranges inside a child took 162 and 140. Reversing two 16,384-word regions took 28,775 versus 24,648. Invalid overlapping and out-of-bounds requests took 52 versus 39 and 40 versus 30 respectively. The region excludes constructing the input buffer and computing its final digest. [Instruction driver](profile.py)
