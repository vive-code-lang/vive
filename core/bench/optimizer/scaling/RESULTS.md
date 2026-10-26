# Native compiler scaling

These measurements time `nativeC` reading and checking Vive source, running its optimizer, and writing C to the null device. The machine ran Lean 4.19 and Linux on an Intel Xeon Platinum 8573C. Each compiler ran on a single pinned logical CPU. Generated cases use three samples per binary. The existing benchmarks use seven. The tables show median elapsed milliseconds.

Every generated program uses one owner. `straight` stores to successive literal offsets, and `same` stores to offset zero each time. `join` adds a branch after those stores. Each of its N arms updates a word and jumps to the same label. In `distinct-join`, the caller supplies the owner, so its extent is unknown at compile time. Each arm also writes a different offset before joining.

| Program | N | Original | Initial passes | With forwarding | Equal-input shortcut | Final |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| same | 1,024 | 20.8 | 22.6 | 22.6 | 23.0 | 22.3 |
| straight | 1,024 | 22.2 | 884.0 | 811.1 | 40.7 | 23.2 |
| join | 256 | 23.0 | 227.8 | 228.3 | 30.0 | 23.1 |
| join | 512 | 51.4 | 1,659.7 | 1,584.0 | 79.3 | 52.3 |
| join | 1,024 | 142.1 | 12,606.0 | 12,080.1 | 235.5 | 144.3 |
| distinct-join | 1,024 | 182.4 | 15,358.2 | 14,785.7 | 4,175.0 | 206.2 |

The original compiler is `7eaff403`. The middle columns are frozen development builds with the initial forward analyses, then load forwarding, then the equal-input shortcut. The final compiler caps the bounds and load-forwarding analyses at 32 facts per edge. It skips recording successful accesses that a retained extent already proves.

A Callgrind run on the 128-arm join attributed 78.1% of instructions to list intersection inside the bounds analysis, including its callees. The solver and its validator both intersected lists even when they agreed. Skipping equal inputs removed that work. The cap also bounded intersections on the differing arm states. At 1,024 arms, the median peak RSS for `join` was 17.25 MiB originally, 49.5 MiB with forwarding, and 17.25 MiB finally. For `distinct-join`, the shortcut used 50.25 MiB and the final compiler used 20.25 MiB.

The final compiler emits zero bounds checks for the 1,024 stores and final read on a known allocation. On `distinct-join`, it emits 2,049 checks versus 2,048 with unbounded facts. The late read gets checked again after its fact falls outside the cap.

| Existing program | Original | Initial passes | With forwarding | Final |
| --- | ---: | ---: | ---: | ---: |
| Pointer walk | 8.1 | 8.2 | 8.2 | 8.1 |
| Recursive tree walk | 8.6 | 8.5 | 8.6 | 8.7 |
| Vector | 9.9 | 10.3 | 10.3 | 10.3 |
| Prefix digest export | 8.1 | 8.2 | 8.1 | 8.2 |

Run these commands from `core/` to repeat the measurements.

```sh
lake build nativeC
python3 bench/optimizer/scaling/run.py --cpu 0 > scaling.csv
```

Select a logical CPU allowed by the host or omit `--cpu`. Repeat `--compiler` to compare binary snapshots on the same generated inputs. Each CSV row includes exit status, elapsed time, CPU time and peak resident memory. The driver uses Linux `wait4` resource accounting, GNU `timeout` and optional `taskset`. The generated Vive files live in a temporary directory.

## Instruction lookup during type inference

The elaborator used to walk an instruction list from its head for every program-counter lookup. It now builds one array per procedure and indexes that array while propagating types. We rebuilt `7cc9b0e` with just this change and compared it with the frozen compiler above. The baseline rebuild was byte-identical to the frozen binary. Each cell shows the median elapsed milliseconds over seven runs.

| Arms | Join, list | Join, array | Distinct join, list | Distinct join, array |
| ---: | ---: | ---: | ---: | ---: |
| 1,024 | 139.0 | 127.1 | 207.4 | 180.9 |
| 2,048 | 516.6 | 404.9 | 784.4 | 576.3 |
| 4,096 | 2,010.7 | 1,420.9 | 2,863.9 | 1,988.8 |

Across 31 runs per binary, medians for the four existing programs agreed to 0.1 ms. The compilers agreed exactly on exit status, standard output and standard error for 92 invocations. The 78 accepted cases emitted identical C. The 14 rejected cases produced identical diagnostics. The rejections include disagreeing types at a join and an unreachable label.
