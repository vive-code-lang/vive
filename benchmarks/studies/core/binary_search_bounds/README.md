# Binary-search bounds checks

The first study removes the midpoint check from the C emitted by Core at `4060a812`. The second uses the updated shrinking search window at `28faa9d0` and removes the midpoint check, the check on the last element inside that window, or both. The caller still handles a miss when the insertion position reaches the end of the vector. Each compares the checked and edited workers with the original standard-library Rust and Clang++ controls.

Each call allocates and fills an ordered vector with duplicate even keys. It queries every key in order or in the original deterministic mixed order, folds both the insertion position and the hit bit into a 64-bit digest, and releases the vector. The native caller measures elapsed time around complete calls. Its independent Python oracle uses `bisect_left`.

```sh
./benchmarks/bench study core-binary-search-bounds-controls
./benchmarks/bench study core-binary-search-bounds-controls -- --edition window --shape 65536-mixed --full --out /tmp/search-window.json
./benchmarks/bench study core-binary-search-bounds-controls -- --full --out /tmp/search-all.json
./benchmarks/bench study core-binary-search-bounds-controls -- --history --out /tmp/search-original.json
./benchmarks/bench study core-binary-search-bounds-controls -- --edition frozen --full --out /tmp/search-unification.json
```

The default checks all eight original inputs for each of ten actors, then runs two recorded participant orders for the ordered and mixed 4,096-word vectors. `--full` replays all 384 and 576 recorded observations at eight calls per child, including the 65,536-word inputs. `--check-only` runs the 80 digest witnesses, and `--stage-only` restores both issuers and all workload inputs from Git. The optional `frozen` edition uses the same `28faa9d0` workload and library with the before/after Core compilers, Rust and Clang++. It maps those four actors onto the four-role participant order for a fresh comparison. The two 512-word native matrix cases are `std-slice-search-ordered` and `std-slice-search-permuted`.

Use a Linux x86-64-v3 host with Clang, Clang++, Rust and Lean 4.19.0. The first execution builds the exact historical issuers and actors in `--cache DIR`. `--midpoint-core DIR` and `--window-core DIR` select already built issuers. `--repo DIR` accepts a local Git repository containing the two source revisions. `--before-core DIR` and `--after-core DIR` select prepared compilers for the frozen comparison. The report separates setup time from native observations. `--cpu N` pins the caller and its children.

## Measured behavior

On the Xeon Platinum 8573C, the prepared historical default took 0.398 s for 80 digest witnesses and 40 paired-schedule observations. The complete historical replay took 10.777 s. The frozen default took 0.248 s and its full 384-observation comparison took 3.225 s.

Each entry below is the median of 24 within-trial elapsed-time ratios. Smaller is faster. The first column of treatments uses the earlier source and issuer. The next three hold the updated `28faa9d0` source and issuer fixed.

| Words and query order | Earlier midpoint / base | Window midpoint / base | Window last / base | Window both / base | Post / Rust | Post / Clang++ |
|---|---:|---:|---:|---:|---:|---:|
| 4,096 ordered | 1.135 | 0.906 | 0.999 | 1.004 | 0.914 | 0.690 |
| 4,096 mixed | 0.888 | 0.891 | 0.998 | 0.896 | 1.021 | 0.700 |
| 65,536 ordered | 1.291 | 0.955 | 1.001 | 1.039 | 0.923 | 0.724 |
| 65,536 mixed | 0.946 | 0.975 | 0.996 | 0.980 | 1.001 | 0.742 |

The earlier checked search took 2.40–5.94× as long as Rust. Removing one midpoint guard slowed its ordered inputs. The updated library shrinks the remaining length identically on either comparison outcome and uses a conditional select for the new position. Its unedited worker was within 12% of Rust on all four inputs. [Earlier search](https://github.com/vive-code-lang/vive/blob/4060a812de496b03c59e714f0ad121afaf1b3883/core/std/search.vive) · [Updated window](https://github.com/vive-code-lang/vive/blob/28faa9d0a16774e2270b71827adf138608d650ec/core/std/search.vive)

Both frozen compilers eliminate the interior midpoint guard and retain the last window probe. Their Clang-generated worker instruction sections were byte-identical. The post-unification worker was faster than Clang++ on all four inputs and its largest slower ratio against Rust was 1.021×. [Raw clock rows, compiler roles and digest witnesses](qualification-linux.json.gz)
