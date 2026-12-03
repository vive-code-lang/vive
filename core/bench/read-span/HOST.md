# Checked word spans at the host boundary

DefraDB’s native limit and backward cursor entries can read the caller’s stack frame directly. Median time per limit call fell from 32.90 to 5.10 ns. The cursor fell from 38.95 to 4.21 ns. Borrowing was faster than copying in all 28 paired blocks for both policies. Using scalar arguments was still faster for these fixed frames.

| Query policy | Copied Vive ns | Borrowed Vive ns | Scalar Vive ns | Rust ns | Checked Rust ns | C++ ns | Checked C++ ns | Borrowed/copied [Q1, Q3] |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Limit | 32.90 | 5.10 | 2.33 | 2.52 | 4.62 | 2.21 | 3.89 | 0.159 [0.152, 0.166] |
| Cursor | 38.95 | 4.21 | 2.58 | 2.10 | 3.76 | 2.69 | 3.77 | 0.107 [0.104, 0.113] |

The copied arm made one allocation and one free per call. The other arms made none. Median paired borrowed/scalar ratios were 2.228 [2.123, 2.316] for limit and 1.625 [1.535, 1.687] for cursor. The scalar cursor is the retained four-argument Core control. The scalar limit uses the same policy body with its five input words passed individually. Rust and C++ use their slice APIs over valid host input. The checked Rust and C++ arms add the same count, address and output-alias checks as Vive at the C boundary. The timed inputs satisfy all of these APIs. Each implementation is linked without LTO and remains an external call. Rust can inline a policy into its own caller in a different build.

## Standard-library searches

The source of `lower_bound`, `upper_bound` and `binary_search` is unchanged. The new ABI exposes these existing functions directly. Input preparation happens outside the timer. Lower and upper bound return an index. Binary search returns the first matching index and leaves the C output untouched on a miss. Rust uses `partition_point` and C++ uses `std::lower_bound` or `std::upper_bound`, with an equality check for binary search.

| Search | Words | Vive ns | Rust ns | Checked Rust ns | C++ ns | Checked C++ ns | Vive/checked Rust [Q1, Q3] |
|---|---:|---:|---:|---:|---:|---:|---:|
| lower | 64 | 7.71 | 6.52 | 8.00 | 7.79 | 9.10 | 0.991 [0.963, 1.004] |
| lower | 4,096 | 15.88 | 12.75 | 15.91 | 17.61 | 19.58 | 0.999 [0.995, 1.004] |
| lower | 65,536 | 35.44 | 32.80 | 35.79 | 45.13 | 46.93 | 0.994 [0.977, 1.005] |
| upper | 64 | 8.88 | 6.75 | 9.02 | 9.66 | 11.12 | 1.004 [1.003, 1.006] |
| upper | 4,096 | 18.02 | 15.79 | 18.08 | 22.98 | 24.85 | 0.997 [0.974, 1.000] |
| upper | 65,536 | 42.40 | 36.16 | 42.17 | 52.55 | 54.69 | 1.000 [0.971, 1.015] |
| binary | 64 | 11.14 | 9.04 | 11.45 | 8.79 | 11.21 | 0.953 [0.931, 0.979] |
| binary | 4,096 | 25.75 | 21.04 | 24.03 | 24.73 | 25.58 | 1.082 [1.058, 1.097] |
| binary | 65,536 | 48.13 | 43.39 | 46.91 | 57.78 | 55.75 | 1.030 [1.014, 1.047] |

At 65,536 words, ordinary Rust had lower median time than Vive for all three searches. With the same public pointer checks, lower and upper bound ratios were near parity. Binary search took 1.030 [1.014, 1.047] times the checked Rust time. The arrays contain duplicate runs of three. The deterministic key sequence includes hit and miss positions and repeats every 1,024 calls, so these figures describe a warm repeated-query workload.

## Measurement and correctness

The Vive compiler was `400976b`, its parent was `ab8aad8`, and the port was `2c77020`. The frozen parent compiler inputs match `5e62248`. Tests ran on CPU 68 of an Intel Xeon Platinum 8573C. Clang 18.1.3 and Rust 1.88.0 targeted x86-64-v3 with optimization level 3. Each process times only the batched external calls and result consumption. Constructing node state or stack frames, the installed Rust fallback, database access and allocation auditing are outside the timer.

Each fixed policy has 28 complete seven-arm blocks of 131,072 calls. Each search/size cell has 30 complete five-arm blocks of 32,768 calls. Every arm occupies each position equally often in its cell. The order generator rotates and reverses seeded permutations. Absolute times are medians of per-call block means. Ratios and inclusive quartiles use within-block observations. Every timed digest matches an independent oracle. Each separately instrumented allocation audit covers 1,024 calls. [1,742 timing observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/read-span/results/host-timings.tsv) · [59 allocation audits](results/host-allocations.tsv) · [Toolchain and environment](results/host-environment.json)

The public span passed 13,065 lower/upper/binary calls against a linear-search oracle at GCC and Clang `-O3` and under both ASan/UBSan builds. The same test protected the adjacent pages, exercised an overlap at the final byte, and checked all scalar results on refusal, fault and success. The 742-request compiler comparison retained the output of all 225 previous successes. Three existing standard-library span entries became exportable. The broader type diagnostic changed on 38 existing rejections.

The actual Rust port used pinned DefraDB `76e33a06a85d4e5108a59f2aac92070df70e51de`. The 648 query library tests, 10 cursor integration tests and two limit integration tests all passed. A separate Rust caller using the installed archive and adapter checked 768 limit frames and 180 cursor frames. Direct C preserved the output sentinel on all 72 invalid cursor states. The adapter returned its scalar `(false, 4)`. An untimed link observer counted the four cursor actions 681, 687, 1,228 and 4,898 times across the 10 node tests. It counted limit stop/skip/emit 381, 951 and 552 times. These are observations of actual native calls through the node. [Port and test instructions](https://github.com/vive-code-lang/defradb) · [Node and direct-call results](results/host-node.json)

To reproduce, build each compiler revision and set `PARENT` and `CANDIDATE` to its `nativeC` executable. Set `DEFRADB` to the absolute path of `ports/defradb` in a Vive checkout at `2c77020`. Use a Linux host with glibc for the allocation audits and the indicated native compilers. Run from `core/`.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/read-span/timing/measure.py \
  --parent "$PARENT" --candidate "$CANDIDATE" --ports "$DEFRADB" \
  --parent-revision ab8aad873d50495024a1ebcbd86ddff42337a23d \
  --candidate-revision 400976bea5bd0b35a9ce53f661dd409472e7f077 \
  --port-revision 2c77020fb8d22f93370182dec1376c52d8c56313 --cpu "$CPU" --out /tmp/vive-word-timing
```
