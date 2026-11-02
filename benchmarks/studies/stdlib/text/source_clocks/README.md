# ASCII edit and UTF-16 decode clocks

These two benchmarks time operations on an already constructed 65,536-unit input. ASCII edits mutate an exclusive UTF-8 string in place or allocate the result of a borrowed copy. UTF-16 decoding creates the resulting UTF-8 string. Both original drivers digest the complete result and destroy the owners outside the measured call. Every fresh process checks its digest against the original independent oracle.

| Selector | Original inputs | Original source comparison |
| --- | --- | --- |
| `stdlib-text-ascii-source-clock` | Uppercase to lowercase, already lowercase, mixed Unicode uppercase, mixed ASCII borrowed copy | `faf5ff62` and `03038579`, both issued by `2b90fe84` |
| `stdlib-text-utf16-source-clock` | Strict ASCII, BMP and astral decode, and lossy decode with a final unpaired surrogate | `d75ee1fd` and `6488a3f1`, both issued by `450eaad2` |

The first source/issuer preparation and 24 historical checks took 178.856 s for ASCII and 167.809 s for UTF-16. After the two native issuers had already generated the frozen exports, preparing and checking both frozen Core, Clang++ and Rust products took 1.555 s and 0.947 s respectively.

The normal command runs one input on the first link layout with the two historical Vive implementations and Rust. On a prepared Xeon Platinum 8573C worker it took 1.160 s for ASCII edit and 0.239 s for UTF-16 decode.

```sh
./benchmarks/bench study stdlib-text-ascii-source-clock
./benchmarks/bench study stdlib-text-utf16-source-clock
./benchmarks/bench study stdlib-text-utf16-source-clock -- --history
./benchmarks/bench study stdlib-text-utf16-source-clock -- --all --original-order --cpu 66 --sibling 67
./benchmarks/bench study stdlib-text-ascii-source-clock -- --all --comparison matched --blocks 4 --prepared /path/to/prepared --cpu 66 --sibling 67
```

Choose an available physical CPU and its idle SMT sibling for elapsed comparisons. The historical products use Clang 18, Rust 1.88.0, Lean 4.19.0 and the source preparation shared with the historical text studies. Supply the tool paths with `--cc`, `--cxx`, `--rustc` and `--lake` where needed. `--cache` selects the issuer and input cache, and `--products` selects the linked program cache. The matched comparison also needs the two compiled Core exports from the native module’s normal preparation. Qualification reused the public `2111e6828` preparation of `b5df8260c` and `c6014b6e7`. It runs the frozen before/after Core products, an independent Clang++ implementation and Rust inside the same operation timer.

`--history` regrades all 882 saved children, including refusals, and independently recomputes all 176 published counts, medians and quartiles. `--all --original-order` uses the original six treatment orders, repetitions, two link placements and CPU/wall admission. The full original-order fresh runs took 121.384 s and 6.168 s respectively. The twelve regenerated historical ELFs and all 28 compared source, worker, driver, padding and Rust archive records match the retained products byte for byte.

On the two complete, position-balanced seeds, post/pre stayed within 3% across both families. The UTF-16 worker and both complete link placements had byte-identical before/after machine-code sections. The four prepared UTF-16 decodes took 1.049–1.377 times upstream Rust and 0.470–0.525 times Clang++. The three in-place ASCII edits were within 1.1% of Rust. The separate borrowed ASCII copy took 1.035–1.066 times Rust. These prepared measurements complement the instruction profiles and the existing UTF-16 conversion issue. The checked-in measurements retain each operation, link layout, treatment order and complete output. [UTF-16 conversion issue #139](https://github.com/vive-code-lang/vive/issues/139)
