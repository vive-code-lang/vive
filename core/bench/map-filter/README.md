# Hash map filtering

The filter owns its open-addressed table until close. Each visit hands the caller an exclusive value and lends the resident key. The caller can restore that value, supply a replacement, or extract the original key and value. Closing early leaves unvisited entries intact. After extraction, the cursor revisits the original bucket because backshifting may have moved its successor there.

With the Core compiler at `943f4c94`, Rust 1.88 supplied independent retain and extract results for 1,616 cases per element type. The native observer followed 16,175 original key borrows, 1,929 backshifts and 36,038 owner releases. Four malformed clients were rejected. The mandatory-value fixture kept its original obligation through close and a later allocation in 303 histories. [Rust comparison](check.py) · [Mandatory values](held_check.py) · [Reference transfer equations](Filter.lean)

At 65,536 dense word entries, extracting half took 4,412,065 instructions versus 7,199,878 in Clang++ `std::unordered_map`. Keeping every entry took 1,966,134 versus 655,391. The measured region excludes table construction and destruction. The full table includes both dense and sparse reservations and partial extraction. [Instruction counts](results/clang-filter.tsv)

From `core`, set `RUSTC` to Rust 1.88, `CC` to Clang with its sanitizer runtime, and `LEAN_PATH` to the issuer's built Lean libraries. Run `python3 bench/map-filter/check.py OUT/core ISSUER` and `python3 bench/map-filter/held_check.py OUT/held ISSUER` with fresh output directories. For the registered instruction comparison, run `python3 bench/map-filter/measure.py . ISSUER OUT/cost` with Clang 18, Clang++ 18 and Valgrind. Use absolute paths for the issuer and output.

## Replaying the original observer

The history above used compiler `943f4c94`. Replaying with Core `6110b259` and GCC on Linux stops in the instrumentation. The inserted `filter_borrow` observer expects a pointer to the visit. The generated function supplies the visit by value, so compilation stops at that hook. Use the recorded compiler for the historical trace. To investigate the difference, follow the [collection setup](../collections/README.md#check-the-operation) from `core/` and run the probe through Lake.

```sh
lake env python3 bench/map-filter/check.py "$(mktemp -d)/filtered-map" "$PWD"
```
