# Pixel layout lookup

Does packing the two constant results of a [pixel format decoder](layout.vive) reduce time per lookup? Use a 5% paired change on at least two seeds as the smallest useful effect. Compare both [input shapes](case.toml). A greater gain on mixed keys suggests a change in dispatch cost. Check the generated code for changes to the common result-pointer checks as well. If the effect is small, check several code placements before attributing it to the compiler.

An image reader uses a tag to find the channel count and the byte stride of one pixel. In this synthetic format, tags `0x80` through `0x8f` encode one to four channels in bits 2–3. The low two bits select one, two or four bytes per channel. A zero width code is reserved. Reserved and unknown tags return the pair `(0, 0)` successfully. The [C++](baseline.cpp) and [Rust](baseline.rs) baselines use a table of byte pairs and the same two checked word outputs.

The [driver](workload.cpp) verifies both outputs by decoding the tag bits for all 256 byte values and two wider keys. Overlapping or missing output pointers must refuse without writing. The timed loop cycles through 8,192 tags prepared from the block seed. The mixed sample draws from `0x80` through `0x90`, including all three interior gaps and both sides of the lookup window. The hot sample replaces about 90% of these draws with `0x89` (three 8-bit channels). Each iteration includes one external call, its status check and accumulation of both results. Input generation, verification and warmup are outside the clock.

Run from the repository root. These cases are selectable by name and add no time to the default suite.

```sh
dir=$(mktemp -d)
./benchmarks/bench check 'opt-pixel-layout-*' --out "$dir/build"
./benchmarks/bench run 'opt-pixel-layout-*' --built "$dir/build" --seed 101 --out "$dir/r1"
./benchmarks/bench run 'opt-pixel-layout-*' --built "$dir/build" --seed 202 --out "$dir/r2"
./benchmarks/bench compare "$dir/r1/results.json" "$dir/r2/results.json" --baseline cpp --minimum-effect 0.05
```

For a compiler comparison, pass [both revisions or installed wheels](../../../../README.md#compare-alternatives) to `check` and use `--baseline before` in `compare`.
