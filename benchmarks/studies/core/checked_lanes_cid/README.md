# Parent-block content ID generation

Both studies call `defra_core::block::generate_cid_from_bytes` in upstream Rust76 at `76e33a06a85d4e5108a59f2aac92070df70e51de`. Each process reads the same canonical 334-byte DAG-CBOR parent and checks the complete CID against the upstream result. Every linked provider also passes the canonical parent round-trip test.

The instruction study runs the original 128-call measurement between the Callgrind client marks. The default compares the held and integrated Clang-issued providers. `--all` selects 53 original process observations from 12 compiler-policy comparisons, with their actual Clang or GCC host compiler. `--panel` selects a single comparison. `--comparison matched` measures the two frozen Vive compilers, Clang++ and upstream Rust through the same database call. Valgrind masks the x86 SHA instruction feature on the qualified worker. The output records what each native and instrumented process observed.

The native clock uses the original application timing example. After checking the first result and warming 1,024 calls, it clocks repeated complete CID generation with both wall and process CPU time. The normal selection runs two blocks of four position-balanced quartets at 4,096 calls per child. Each quartet contains upstream Rust, two independent invocations of the same held program, and the selected checked program. `--original-order` uses the 24 published Clang and GCC blocks and 131,072 calls per child. The matched comparison uses the same before/after Core programs, with upstream Rust and Clang++ as independent reference cells.

```sh
./benchmarks/bench study core-checked-lanes-cid-counter -- --history
./benchmarks/bench study core-checked-lanes-cid-counter -- --rust-repo /path/to/defradb-rust
./benchmarks/bench study core-checked-lanes-cid-counter -- --all --jobs 4 --rust-repo /path/to/defradb-rust
./benchmarks/bench study core-checked-lanes-cid-clock -- --history
./benchmarks/bench study core-checked-lanes-cid-clock -- --rust-repo /path/to/defradb-rust --cpu 66 --sibling 67
./benchmarks/bench study core-checked-lanes-cid-clock -- --comparison matched --rust-repo /path/to/defradb-rust
```

The source checkout must contain the pinned upstream Rust revision. The study uses Linux x86-64, Clang/Clang++ 18, GCC 13, Lean 4.19.0 and Cargo/Rust 1.99.1. Callgrind and its client headers are needed for the instruction study. `--cache` stores the linked programs and the separate stock and checked Cargo builds. `--offline` uses an existing complete Cargo registry and Git cache. `--cargo-home`, `--cargo`, `--rustc` and `--lake` select explicit tool installations. `--sdk before=/path/to/core --sdk after=/path/to/core` reuses the two frozen issuers. Select an available physical CPU and its idle SMT sibling for a native elapsed comparison.

The prepared instruction default took 0.573 s and all 53 exact original counts took 3.923 s with four parallel Callgrind jobs. The native default took 0.398 s. Its fresh 24-block original-order run took 60.314 s and checked 384 new processes. Both frozen compilers and the native reference implementations were within 1.3% of one another on two SHA-enabled seeds. Under Callgrind, the two checked compilers used 3,669,775 instructions, Clang++ 3,393,807 and upstream Rust 2,242,701. The linked maps locate over 98% of each arm in its software compression routine.

The native historical tape includes all 848 completed children and independently regrades its 24 admitted blocks, wall/CPU ratios and rank intervals. The held `25738` counter used the public-default worktree after its merge at `00cdaac7`. The candidate’s parent `352b1d65` appears separately in the earlier measurements. The source recipes and original argv identify both comparisons.

The examples and timing shim are Vive benchmark sources. The prepared Rust76 products carry the upstream APL, BSL and DCL notices from the pinned source tree. The study reads the previously published Vive provider and its narrow upstream substitution from Git.
