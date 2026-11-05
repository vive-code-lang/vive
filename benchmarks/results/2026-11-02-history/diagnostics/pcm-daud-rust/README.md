# D-Cinema PCM wire encoding

Each call converts 1,024 little-endian 16-bit samples into 3,072 D-Cinema bytes. Each output holds the reversed sixteen input bits above four sync bits. The public Rust control writes the three wire fields through safe slice indexing. The ordinary zero-call grade covers every 16-bit word, and the separate controls also check 32 destination guard bytes and three refusals.

The two entries in each cell are the paired medians from seeds 20261102 and 7112026. The four-arm runs used the original host compilers, eight interleaved blocks, and a 1 ms sample target. Pre and post are b5df8260c and c6014b6e7. The public Rust source and the exhaustive oracle are at 02ebe3ec. The seven PCM cases share one executable. Both hosts checked and timed all seven.

| Host | Post/pre Vive | Post/Clang++ | Post/Rust, original slice | Post/Rust, public fields |
| --- | ---: | ---: | ---: | ---: |
| Apple M5 Max | 0.989× / 0.993× | 1.611× / 1.631× | 0.293× / 0.295× | 1.569× / 1.647× |
| Xeon Platinum 8573C | 0.997× / 0.990× | 15.975× / 15.871× | 5.651× / 5.670× | 12.205× / 12.123× |

Across the 42 case, host and comparator combinations, three paired classifications changed. M5 DAUD encode/Rust moved from faster to slower. M5 u32be bias/Rust became inconclusive because one interval includes 1.0, and Xeon s8 bias/Clang++ moved from inconclusive to faster.

The source-level comparison held the input, output, ABI, checked programs and C++ baseline fixed. Twelve blocks per seed compared the original three-byte slice copy with safe indexed stores and an independent raw-pointer loop.

| Host | Slice/Clang++ | Safe fields/Clang++ | Pointer fields/Clang++ |
| --- | ---: | ---: | ---: |
| Apple M5 Max | 5.597× / 4.941× | 0.996× / 1.007× | 1.000× / 0.999× |
| Xeon Platinum 8573C | 2.799× / 2.797× | 1.303× / 1.307× | 1.300× / 1.299× |

On M5, Clang++ and both field-store Rust controls emitted two interleaved `st3` stores. The original Rust slice copy emitted none. The three Xeon Rust exports started at the same ELF symbol address, 25,856. Safe and pointer stores produced comparable times on both hosts. The standing checked-map issue concerns the mixed-width outer loop. In the independent Xeon lowering experiment, an element-counted loop cut the 1,024-sample checked encoder from 3,981–3,990 ns to 250 ns. [Checked map intervention](../pcm-maps.md) · [Issue #90](https://github.com/vive-code-lang/vive/issues/90)

Run the seven cases from clean pre- and post-unification Core checkouts. Use the same run command with seed 7112026 for the second schedule.

```sh
set -- pcm-s8-bias pcm-s16le-copy pcm-s16be-swap pcm-u16be-bias pcm-u32be-bias pcm-daud-encode pcm-daud-decode
./benchmarks/bench prepare "$@" --before BEFORE --after AFTER --out INPUTS
./benchmarks/bench check "$@" --prepared INPUTS --out BUILD
./benchmarks/bench run "$@" --built BUILD --seed 20261102 --blocks 8 --sample-ms 1 --out RESULTS
```
 On the Xeon reference host, the measured process was pinned to CPU84 with sibling85 idle. The M5 reference runs used the Darwin scheduler.

To replay the six-arm diagnosis from a complete four-arm build, run `python3 benchmarks/results/2026-11-02-history/diagnostics/pcm-daud-rust/replay.py --built BUILD --output CONTROLS --measure`. The diagnostic reads the two actual public Rust sources from Git and builds the independent pointer control with the same Rust flags. Omit `--measure` to run the complete output and refusal checks alone. The source-host six-arm records call the original slice binding `rust`; the replay calls it `rust-slice`. [All seven four-arm reports, separate diagnostic clocks and original observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/pcm-rust-wire.json.gz)
