# Packed byte selection in registered FFmpeg filters

On six packed 8-bit inputs, the ordinary compiler’s selected loop took 18.1–21.8% of the previous compiler’s resident filter CPU time. Both compilers lowered the same Vive map. Whole FFmpeg took 42.7–61.2% of the previous compiler’s CPU time. At 1080p, resident time was within 1% of stock FFmpeg. At 352×288 the checked filter remained 7.8–9.6% slower than stock.

The compact loop saved 512 bytes of executable code. It took 32–68% more CPU in the six eligible resident cases, slower in all 24 groups for each case. Complete CLI medians increased by 3.7–19.7%. Speed builds keep ordinary Clang lowering. Builds explicitly optimizing for size use the scalar path and reproduce the previous compiler’s row objects and complete programs byte for byte. [Paired results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/packed-lanes/results/paired.tsv) · [Sizes and rebuilds](results/products.json)

## Identical source and the shipping control

The FFmpeg 8.1.1 build and its `extractplanes` and `alphaextract` registrations come from R20 `918b011b5e1ef1bf6af0a68b384463524dcb675a`. The timed Vive input is the 2,321-byte `experiments/alternate-map.vive` in `ports/ffmpeg/avfilter/extractplanes/packed-row-timings.tar.gz` at port study `62db59ed3580c287aa6b888eeed8c669d8544b51`. The parent and candidate compile identical input using the same R20 byte-range standard library. The map selects the high or low byte of a word dynamically. In the eligible application calls it extracts one channel of a packed two-, three- or four-byte pixel.

The **shipping** R20 `ports/ffmpeg/avfilter/extractplanes/rows.vive` is a 1,223-byte handwritten scalar program. On this source the compilers produced identical 3,675-byte C units, 377-byte object `.text`, static archives and full 30,308,824-byte FFmpeg executables. Twenty complete shipping-source CLI runs matched 330,596,352 expected output bytes. Using the map in this port requires changing its source. [Input identities and commands](results/cohort.json)

## CPU time and code size

Each cell reports the median of 24 within-group process CPU ratios. Values below one use less CPU. The compact arm is a C-only diagnostic. The 16-bit packed and 10-bit planar controls exercise other paths in the same binaries.

| Pixels and planes | Size | Selected / parent, resident | Selected / stock, resident | Compact / selected, resident | Selected / parent, CLI | Selected / stock, CLI | Compact / selected, CLI |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| RGBA alpha | 352×288 | .218 | 1.096 | 1.504 | .600 | 1.018 | 1.107 |
| RGBA all | 352×288 | .206 | 1.094 | 1.561 | .431 | 1.039 | 1.175 |
| RGB24 all | 352×288 | .194 | 1.078 | 1.682 | .426 | 1.036 | 1.197 |
| RGB48BE all | 352×288 | .998 | 1.525 | .999 | 1.002 | 1.175 | 1.001 |
| YUVA420P10BE all | 352×288 | 1.005 | 1.067 | .998 | .988 | 1.014 | .997 |
| RGBA alpha | 1920×1080 | .210 | 1.009 | 1.322 | .612 | 1.007 | 1.037 |
| RGBA all | 1920×1080 | .202 | 1.003 | 1.336 | .563 | .999 | 1.058 |
| RGB24 all | 1920×1080 | .181 | 1.009 | 1.433 | .508 | 1.004 | 1.076 |
| RGB48BE all | 1920×1080 | 1.000 | 1.381 | 1.001 | 1.012 | 1.083 | 1.001 |
| YUVA420P10BE all | 1920×1080 | 1.002 | 1.005 | .998 | 1.018 | 1.012 | .999 |

| Clang 18 `-O2` product | Previous compiler | Selected | Compact diagnostic |
| --- | ---: | ---: | ---: |
| Row object `.text` | 1,092 | 2,197 | 1,685 |
| FFmpeg `.text` | 21,044,917 | 21,046,021 | 21,045,509 |
| Unstripped FFmpeg file | 30,308,896 | 30,312,992 | 30,308,896 |

At `-O2`, the selected Clang build adds 1,104 bytes of executable code and one 4,096-byte page to the file. Disabling unrolling alone reproduced the compact diagnostic object exactly. When the compiler requests size optimization, the final emitter omits the speculative prefix. The table gives row `.text` bytes. The surrounding FFmpeg libraries use their original R20 flags.

| Row toolchain | Previous compiler | With prefix enabled | Final compiler |
| --- | ---: | ---: | ---: |
| Clang 18 `-O2` | 1,092 | 2,197 | 2,197 |
| Clang 18 `-Os` | 995 | 1,504 | 995 |
| Clang 18 `-Oz` | 672 | 1,321 | 672 |
| GCC 13 `-O2` | 1,062 | 1,426 | 1,426 |
| GCC 13 `-Os` | 803 | 1,168 | 803 |
| GCC 13 `-Oz` | 803 | 1,165 | 803 |

All six final row objects, archives, complete FFmpeg executables and resident programs matched the relevant reference byte for byte. Each of the four size configurations also passed 79,200 guarded row calls, including the 7,588 refusals with visible prior writes. The timing cohort used `-O2`.

## Procedure and reproduction

The machine was an Intel Xeon Platinum 8573C running Linux x86-64. Four programs ran in each group. `native` used the stock C filter. `base` used the previous Core compiler, `selected` the checked projection, and `compact` the same generated C with Clang unrolling, interleaving and vectorization disabled on the three new loops. Every Vive arm reused the R20 headers, objects and registered filter. Only the packed row object in `libvive_extractplanes.a` was replaced. The same resident driver was relinked against all three Vive libraries.

The CLI first wrote the requested planes as raw video. Every byte matched an independent channel sampler on four deterministic frames, totaling 165,298,176 bytes per arm across ten inputs. Generate the four source frames by cycling the byte sequence 0–255 from offsets 3, 23, 48 and 127 respectively, stopping at each format’s full frame extent. The resident graph also checked four frames and reported its verified byte count. Timed resident and CLI processes then handled 128 SD or 24 HD frames. The CLI wrote to `/dev/null`. Resident CPU and wall clocks surround the filter workload. CLI CPU is `wait4` user plus system time, and CLI wall time includes process startup and exit.

All timed processes were pinned to logical CPU 12 at nice 19. We sampled `/proc/stat` for both SMT siblings around each child and retried an entire group if any child saw busy ticks on sibling 13. The twenty cells used shuffled balanced orders in three replicated blocks, with one warmup each. The saved observations include all 480 accepted groups, 1,311 retaken groups and 20 warmups across 7,244 children. Work elsewhere on the shared host could still affect timings. Quartiles in the TSV are the inclusive 25th and 75th percentiles of the paired ratios. [Complete samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/packed-lanes/results/ffmpeg-samples.jsonl.gz) · [Recompute the table](recompute.py)

To rebuild the row, export `extract_packed` as `vive_extract_packed` with the compiler under test and compile the C with `clang-18 -std=c11 -fPIC -I CORE/runtime -include R20_LINK/vive_extractplanes.h -O2 -c`. Replace `extract_packed.o` in a copy of the installed `libvive_extractplanes.a` with `ar rcs`. Obtain the original complete link command from `make -snW libavfilter/libavfilter.a V=1 ffmpeg_g`, substitute that archive and retain the rest of the link order. For the resident executable, replace the `fftools/*.o` objects with the unchanged study `resident.o`. The cohort file gives all 80 command lines and their logical paths. Run `python3 core/bench/packed-lanes/recompute.py` to read the complete sample archive without rebuilding FFmpeg.

## Source and safety boundaries

The measured Core parent was `d55f078423b121121dad9055ffafced5c793c565` and the measured selection was `d0dc43a132237f5e4e5fdbc09028576dcf06d705`. The qualified proof integration `5aa31579eff736f1f07f50165be77d1893adda28` preserves public parent `fd05c728`. Its entire Core tree matches the tested `f8e204c7` composition. Each of 91 exports matched its own measured arm after those Core changes. Freshly compiled row C, objects, archives, FFmpeg and resident programs matched both measured arms byte for byte.

Final compiler `2aac4550ca338d91d7e4d24c40473aa6f55547e5` adds the explicit size-mode choice. Of 91 exports, only the mapped row changes from its measured compiler. Its C grows from 12,475 to 12,577 bytes through three preprocessor guards. Its `-O2` registered products match the measured selection byte for byte. Four current H.264 exports, the typed DefraDB stream and the document index key produce identical C, GCC 13 objects and Clang 18 objects across the release parent and final compiler.

At the qualified proof revision, the Core build audited the mapper and arbitrary-length disjoint-prefix proofs. The composed audit checked 6,370 declarations with the standard `propext`, `Quot.sound` and `Classical.choice` axioms. The interpreter matched 3,708 map and ownership histories plus 490 full row histories, and 150 changed checked instruction graphs refused selection. GCC 13 ASan/UBSan and Clang 18 ThinLTO each passed 95,040 map calls and 79,200 application-row calls. These included 7,588 disjoint calls with writes visible before refusal. The remaining theoretical boundary is the complete refinement from all matched loop instructions through emitted C to native execution. The independent held R20 compiler and its separate five-arm timings are outside this cohort. [Machine proofs](https://github.com/vive-code-lang/vive/blob/5aa31579eff736f1f07f50165be77d1893adda28/core/Vive/Values/PackedLane/Semantics.lean)
