# Mutable ordered-map clocks

Each child constructs a map, opens a mutable pair, value or range iterator, edits through that iterator and closes it. Only open/edit/close runs under the clock. The driver reads back the complete ordered map and checks the value digest after every call. The 24 inputs cover empty, one-step and exhausted traversals on 4,096- and 65,536-entry maps, moving forward or alternating ends. Historical checked Core, Rust `BTreeMap` and Clang++ `std::map` run under both original link layouts. [Original operation source](../../../../core/bench/btree-order/mutate_cost.vive)

The default runs one exhausted 4,096-entry range in four paired blocks. A Linux machine with Git history, Lean 4.19.0, Clang/Clang++ 18 and Rust 1.88 can prepare the frozen checked issuer and three controls. The cache is shared between preparation and replay.

```sh
export CC=clang-18 CXX=clang++-18 RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
export VIVE_ORDERED_MUTATION_CACHE=/tmp/vive-ordered-mutation
python3 -I -S benchmarks/studies/stdlib/ordered_mutation/prepare.py --cache "$VIVE_ORDERED_MUTATION_CACHE"
./benchmarks/bench study stdlib-ordered-mutable-clocks
./benchmarks/bench study stdlib-ordered-mutable-clocks --input mixed-pairs-4096-4097 --calls 4
./benchmarks/bench study stdlib-ordered-mutable-clocks --regrade-only
```

The full clock crosses all 24 inputs, both baselines and both placements. Use `--all --original-order` for the eight archived block orders and calls per child. `--batch-divisor 4` keeps each original input and shortens its batches. `--cpu N --sibling M --min-cpu-wall .98` applies the original whole-child CPU threshold and rejects pairs that observe busy ticks on the sibling. The independent Clang++/Rust controls and exact schedule are reconstructed from the original source and all 3,628 child records. [Original schedule and elapsed observations](original.json.gz)

On the Xeon, clean preparation took 104.88 s and the cached representative command took 0.19 s. All 96 cells took 71.41 s in eight blocks at quarter batches and 39.18 s in four independently shuffled blocks. Checked Vive took about 19–20 times as long as Rust to exhaust 4,096 pairs while alternating ends. The existing iterator issue tracks traversal-stack and direction-dispatch costs. [Qualification and all 96 ratios](qualification.json) [Issue #92](https://github.com/vive-code-lang/vive/issues/92)
