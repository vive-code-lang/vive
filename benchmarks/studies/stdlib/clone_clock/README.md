# Prepared slice clone clocks

These Linux x86-64 studies time one clone into an existing destination. Each subject allocates and fills its source and destination before starting the clock. Its clock stops before it folds both complete vectors into the result. Replacing a boxed owner allocates and releases its payload inside the measured clone. The reuse case copies two words into an existing box. [Original clock and independent controls](../../../../core/bench/clone-from-slice)

| Study | Original source and compiler | Paired cells |
| --- | --- | --- |
| `stdlib-clone-from-slice-clock` | Cursor source `eda45ac8d`, Core `f35ec1b5a` | Twelve word, reused-box and replaced-box inputs in two link orders against Rust and Clang++, giving 48 cells |
| `stdlib-borrowed-clone-clock` | Mutable-child source `24cfc7180`, Core `8cb65a788` | Whole words, whole reused boxes, whole replaced boxes and interior reused boxes in two link orders against the cursor and Rust, giving 16 cells |

A whole word case clones 65,536 eight-byte slots. Whole owner cases clone 4,096 two-word boxes. The interior case clones 2,048 slots into the middle of a 4,096-slot destination. The earlier grid also includes empty and short ranges. Clang 18.1.3 compiled the two Vive products and the independent C++ control. The Rust control used 1.88.0. The two historical compiler pins implement distinct stages of this library experiment. [Earlier table](../../../../core/bench/clone-from-slice/results/elapsed.tsv) · [Mutable-child table](../../../../core/bench/clone-from-slice/results/borrowed-elapsed.tsv)

```sh
./benchmarks/bench study stdlib-clone-from-slice-clock -- --cpu 92
./benchmarks/bench study stdlib-borrowed-clone-clock -- --cpu 84
./benchmarks/bench study stdlib-borrowed-clone-clock -- --full --cpu 84
./benchmarks/bench study stdlib-borrowed-clone-clock -- --full --recorded-calls --cpu 84
./benchmarks/bench study stdlib-borrowed-clone-clock -- --history
```

The default runs two balanced pairs per cell with one prepared clone per child. The full run calibrates each cell with the original pilot algorithm and runs eight balanced pairs. It preserves the original child CPU-to-wall floor and zero busy ticks on the physical sibling. `--recorded-calls` reuses the exact original per-cell counts. `--history` regrades all 1,542 original child observations, including pilots and refused pairs, against the two published tables. A cold source build needs Lean 4.19.0, Clang/Clang++ 18 and Rust. `--issuer` can point to the matching existing Core SDK. The earlier compiler uses the public source recovery shared with stable retain. [Build and source pins](prepare.py) · [Original observations](originals.json.gz)

The genuine retained executables and both fresh source builds passed all 64 cells. The fresh calibrated schedules admitted all 128 mutable-child and 384 earlier cursor pairs. Fixed-count runs also admitted all 512. Bounded warm commands took 0.260 and 0.453 seconds. [Qualification](qualification.json) · [Original-product and fresh raw runs](../../../results/2026-11-02-history/evidence/stdlib/clone-clock)

On the Xeon the mutable-child word copy took 1.26–1.29 times Rust across both link orders and calibration modes. Its object uses a range and overlap check followed by an unrolled 128-byte AVX copy. The Rust word control calls the system `memcpy`. Whole and interior reused-box clones took 1.20–1.24 times Rust. The selected implementation traverses the existing mutable child and the Rust control assigns the two words through an existing box. Replacing a box took 0.85–0.88 times Rust. These observations concern the pinned original products. The current catalog's whole-call vector and slice clocks include separate work. [Vector performance issue](https://github.com/vive-code-lang/vive/issues/146)
