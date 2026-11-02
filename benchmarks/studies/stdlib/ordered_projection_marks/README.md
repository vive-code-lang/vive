# Ordered projection instruction counts

The whole-call study builds a B-tree, opens and clones its key or value cursor, walks both cursors, emits each value and remaining length, then releases the cursors and tree. The phase study measures construction, traversal and destruction separately. Input parsing and result checks stay outside the marks. The sixteen input tapes cover keys and values on eight geometries, including empty, mixed-direction, exhausted and late-clone walks. [Original fixture](../../../../core/bench/btree-iteration/profile.py)

On x86-64 Linux, put Lean 4.19.0, Clang/Clang++ 18 with GNU libstdc++, Rust 1.88.0 and Valgrind on PATH. The launcher builds the selected programs from the public Git history. It shares the checked exporter, Rust controls and Clang++ control with the ordered projection clocks. Three library patches restore the measured tree-frame and leaf trials. A fourth patch recreates the original generated-C field-forwarding experiment. [Source treatments](sources.json)

```sh
export CC=clang-18 CXX=clang++-18 RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
export VIVE_ORDERED_MARKS_CACHE=/tmp/vive-ordered-projection-marks
./benchmarks/bench study stdlib-ordered-projection-whole-guest
./benchmarks/bench study stdlib-ordered-projection-phases-guest
./benchmarks/bench study stdlib-ordered-projection-phases-guest --list
./benchmarks/bench study stdlib-ordered-projection-phases-guest --family checked-forwarded-cost --input keys-mixed --phase traverse --out /tmp/ordered-traverse
./benchmarks/bench study stdlib-ordered-projection-phases-guest --all --jobs 8 --out /tmp/ordered-phases
```

The default whole-call run compares Vive and Rust on the 240-key mixed input. The default traversal compares checked field forwarding, its previous checked issuer, Rust `BTreeMap` and Clang++ `std::map` on that same input. Use `--check-only` for an unprofiled complete-output comparison. With `--out`, `report.json` maps each source treatment and input to its executable and raw Callgrind file. The elapsed studies have their own paired CPU clock and two physical placements. [Elapsed study](../ordered_forwarding/README.md)

The five original packages retain 1,008 instruction counts. Another transfer carries 32 of the same program, argument, input and output combinations. Across all fourteen named treatments, 32 distinct executables perform 720 distinct marked operations. Both the held and source-built executables reproduced every instruction count and complete output on a Xeon Platinum 8573C. All 24 emitted checked C units matched their originals byte-for-byte. Cached defaults took 0.52 s for the whole call and 0.90 s for the traversal. Eight jobs covered the complete whole-call and phase studies in 3.44 s and 20.80 s. [Qualification](qualification.json)

Checked field forwarding cut traversal instructions by 5.3–17.7% across all sixteen inputs. Construction and destruction counts stayed constant. Forwarding the same two owner fields in generated C reproduced all sixteen checked traversal counts exactly. The mixed 240-key traversal used 62,621 instructions before forwarding and 52,293 after, compared with Rust’s 21,906 and Clang++’s 20,654. [Ordered-range issue](https://github.com/vive-code-lang/vive/issues/149)
