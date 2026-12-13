# Recursive owning activation frames

Use the [native workload](../../../cases/core/runtime/activation_frames/case.toml) to measure recursion at the frame growth boundary. Depths 32 and 33 are in the default suite. Use the replay drivers below to count allocations, inspect output staging or test a limited stack.

The original Core program owns one word buffer across each recursive call. It returns through different odd and even continuations, releases the retained buffer and preserves a recoverable failure on the even branch. The fast native cases retain the original depths 0, 1, 32, 33, 255 and 1,024. Each complete call checks the returned word against an independent closed form. The Clang C++ and Rust controls implement the same allocation and release behavior.

The historical experiment compared the ordinary compiler at `a255992e6` with explicit activation frames at `d5407d8c8`, alongside direct and iterative C++ and Rust. It separately tested a 25,000-deep call on a 512 KiB stack, refusals and cleanup. The normal native cases use direct C++ and Rust, with the original separately compiled wrappers around system allocation and release so the compiler cannot erase an unobserved buffer. The diagnostic study uses the original shared allocator hooks to count acquisitions and releases separately from the elapsed clock.

## Compare recursive calls

From the repository root, run the first command to time two Vive compilers, Clang C++ and Rust on the same workloads. The second command also measures the iterative C++ and Rust controls, counts allocation events, records object sections and checks the stack limit. It needs a built `nativeC` in each checkout, Clang 18, Rust and GNU binutils on Linux.

```sh
before=/path/to/before
after=/path/to/after
./benchmarks/bench run 'core-activation-frames-*' --before "$before" --after "$after" --quick
python3 benchmarks/studies/core/activation_frames/replay.py --before-core "$before/core" --core "$after/core" --stack
```

The 512 KiB stack control records any failing child explicitly. Buffer counters count data retained by the source program. Private compiler frame storage is outside the allocator hook.

Both ordinary arms use the [current caller](../../../cases/core/runtime/activation_frames/alternating.vive), which exports only `root`. The two historical arms use the [original instruction sequence](history/alternating-explicit.vive). The replay removes the redundant third call destination for `--original-core` and keeps it for `--framed-core`.

For the historical comparison, build `nativeC` in a checkout of `a255992e6`, then apply `history/explicit-frames.patch` to a second checkout of the same revision and build its `nativeC`. The patch contains the original `d5407d8c8` compiler change. Pass both `--original-core` and `--framed-core`. Use `--profile both --full` for the two original native compilers, 24 blocks and 25,000-deep stack-safe arms. A check-only run still validates allocation and release equality at zero, one and 33 levels.

## Isolate output staging

`python3 benchmarks/studies/core/activation_frames/zero_control.py --prepared /tmp/vive-inputs --built /tmp/vive-run --out /tmp/vive-zero` builds two diagnostic libraries from the actual post-unification C. `zero-shortcut` returns the independently known empty result at the public entry. `direct-output` lets the private worker write directly into the result pointer. Pair either library with the normal run using `--variant NAME LIBRARY`. `zero_ir.c` counts the 128 resident empty calls on Linux with `valgrind --tool=callgrind --instr-atstart=no`. Its labeled region starts after dynamic loading and warmup. Read the marked dump's `totals` field.

`python3 benchmarks/studies/core/activation_frames/output_staging.py --built /tmp/activation-build --full --blocks 12 --seeds 4107 7112026` compares two edits to the emitted scalar export with the stock Vive, Clang C++ and Rust arms. It checks 45 allocation outcomes before timing. `--counter` also measures the marked difference between 128 and 256 zero-depth calls on Linux. Without `--built`, pass the two checkout roots using `--before` and `--after` to prepare and build the cases. `--check-only` runs the allocation and failure checks without timing.

If Lean’s bundled Clang is first on `PATH`, pass `--cc /usr/bin/clang-18` to `output_staging.py` so the C controls use the system standard headers.

Use `--artifacts /tmp/activation-source` to retain the two compiled control libraries and their failure checker. To repeat the default against those products, pass `--built /tmp/activation-build --controls /tmp/activation-source/controls`. Each run executes the 45 fault positions and four paired blocks at depth zero across all six arms. Use the same checked native build for both commands. Omitting `--controls` compiles the controls from its generated C.
