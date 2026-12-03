# FFmpeg disjoint copies after constant folding

On the Xeon Platinum 8573C, `backptr-64-4096` took 2.02× and 2.04× as long after Core unification in the two stock runs. When all three implementations used the same packet addresses and matched code alignment, the post worker took 1.64× as long. Restoring one guarded bulk-copy call in the post C unit produced the same 536-byte linked text section as the pre worker. At entry offset zero the pre, post and repaired workers took 45.49, 74.48 and 45.58 ns per call. [Stock seed A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/measurements/stock-xeon-20261102.json.gz) · [Stock seed B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/measurements/stock-xeon-7112026.json.gz) · [All 5,184 diagnostic samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/ffmpeg-folded-copy/samples.tsv.gz)

FFmpeg's checked back-pointer worker grows a 64-byte history by copying adjacent disjoint spans of 64, 128, 256, 512, 1,024, 2,048 and 64 bytes. Core `b5df8260c` recognizes the checked u8 identity map and emits `vv_copy_disjoint`. Core `c6014b6e7` folds its zero shifts and XOR into register assignments before the matcher runs. The matcher still expects the original operations, so Clang compiles the remaining byte loop. The repair restores the original guarded shortcut and preserves the post worker's fallback and outer admission checks. [FFmpeg source](https://github.com/vive-code-lang/vive/blob/4d6d3a51776bf1dd6ceb1562a39873acda751c71/ports/ffmpeg/avutil/backptr/backptr.vive) · [Optimization order](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/Vive/Core/Optimize/Pipeline.lean) · [Identity-map matcher](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/Vive/Core/IdentityMap/Plan.lean) · [C worker lowering](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/Vive/Core/Native/WorkerBody.lean)

The table gives the range of paired medians across four equal entry offsets. Each cell has 24 blocks. The back-pointer driver uses the same eight packet buffers throughout. The other drivers fork from a common parent so each arm begins with the same heap and stack state and runs the original case's input preparation and output checks. All paired output checksums matched. CPU 95 ran the diagnostic and CPU 84 ran the stock matrix.

| Checked call | Post / pre | Repair / pre |
| --- | --- | --- |
| Back-pointer distance 17, 128 bytes | 1.287–1.407 | 0.999–1.004 |
| Back-pointer distance 17, 4,096 bytes | 1.027–1.029 | 0.999–1.002 |
| Back-pointer distance 64, 4,096 bytes | 1.637–1.645 | 0.999–1.006 |
| IMX KLV packet | 1.121–1.135 | 0.998–1.001 |
| Raw CYUV row | 1.164–1.266 | 1.000–1.007 |
| JPEG / MXPEG scan | 1.069–1.195 | 0.977–0.998 |
| JPEG-LS interleave 0 scan | 1.079–1.165 | 0.994–1.001 |
| 352-wide field-order copy | 0.764–0.769 | 0.997–1.004 |
| PNG None row | 0.878 | 0.998–1.002 |
| 352-wide Bayer vertical flip | 0.897–0.901 | 0.999–1.001 |
| 1,920-wide Bayer vertical flip | 1.047–1.050 | 0.999–1.001 |

Back-pointer distances 1, 2 and 4 use a repeated-word fill. Its hot store loop is present at function-relative offset `0xd0` in both original objects, while their prologues, return paths and linked entry offsets differ. Moving the entries changed the two-byte fill from 0.977× to 1.284× post/pre. In-place field-order calls likewise use a separate move path. VP8 integer16 had identical worker instructions and the same linked entry offset, yet its stock ratio reversed from 0.764 to 1.315 across seeds.

The compiler can preserve the checked identity-map fact when folding these instructions. The large copies and the short rows that benefit from Clang's inline loop give separate checks for the lowering's choice of copy implementation.

## Replay

Run against a normal Linux suite build that includes these 18 profiles. The replay uses the build's recorded compiler commands, derives the single-line repair from its generated C, and links each worker at offsets 0, 16, 32 and 48 within a 64-byte block. It reuses the retained call counts by default. `--matrix` selects another stock matrix's counts, and `--smoke` verifies every workload and placement with one short block. [Native suite build](../../../../README.md) · [Replay source](replay.py)

```sh
python3 benchmarks/results/2026-11-02-history/diagnostics/ffmpeg-folded-copy/replay.py \
  /path/to/native-build --cpu 95 --output /tmp/ffmpeg-folded-copy
```
