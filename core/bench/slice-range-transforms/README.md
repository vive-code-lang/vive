# Range transfers

The library swaps equal-length ranges across two exclusive vectors or disjoint ranges within one vector. Overlapping word copies select the traversal direction before moving any words. An invalid extent returns both original ranges before the first store. Each successful swap retains the original vector backing and transfers its original elements without allocation.

The Rust 1.88 corpus covers 4,648 input ranges. Across word and owner inputs, the native observer checked 57,658 original positions and 32,326 releases. The mandatory-resource fixture covers 336 histories, including later settlement of moved residents. [Rust and native range tests](check.py) · [Mandatory values and rejected aliases](held_check.py)

On the `943f4c94` issuer at 65,536 words, copying 32,768 words toward a higher overlapping destination took 524,316 instructions versus 24,623 for Clang++ `memmove`. Toward the lower overlapping destination it took 458,772 versus 262,156. These are operation-only counts for the checked scalar loop. [Instruction counts](results/clang-ranges.tsv)

From `core`, set `RUSTC` to Rust 1.88, `CC` to Clang with its sanitizer runtime, and `LEAN_PATH` to the issuer's built Lean libraries. Run `python3 bench/slice-range-transforms/check.py OUT/core ISSUER`, `python3 bench/slice-range-transforms/held_check.py OUT/held ISSUER`, and `python3 bench/slice-range-transforms/range_cost.py . ISSUER OUT/cost`. Use fresh absolute output paths. The cost comparison uses Clang 18, Clang++ 18 and Valgrind.
