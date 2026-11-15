# FFmpeg backpointer copy

Use the checked `av_memcpy_backptr` implementation to expand a repeated byte sequence from the output buffer's existing history. Its growing-prefix path borrows `buf[0,prefix]` for reading and `buf[prefix,chunk]` for writing. Each completed copy becomes history for the next one. For periods of one, two and four bytes the source repeats a 64-bit word and handles the remaining bytes separately. The ordinary `bytes` and `mutbytes` types express both algorithms. [Vive source](backptr.vive) · [FFmpeg 8.1.1 source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/mem.c#L447) · [Upstream license](../../upstream/licenses/COPYING.LGPLv2.1)

`ffmpeg.patch` adds `--enable-libvive-backptr`. The C caller supplies a live buffer containing the requested history and output, as the upstream pointer API requires. The public checked entry also accepts an explicit byte extent and returns the written count. A short extent refuses before the first write. A zero backpointer is a no-op. [Integration patch](ffmpeg.patch) · [Public signature](vive_backptr.h)

## Measured behavior

FFmpeg's public CLI decoded a 32-frame MSZH AVI authored with eight pattern periods. Stock and the uninstrumented Vive build matched all 49,152 bytes of the independently generated BGR frame sequence. A separate instrumented build observed 384 Vive calls and 48,688 copied bytes. A second corpus used FFmpeg's G.723.1 encoder. The clean 100-frame input made zero calls. Six damaged voiced packets exercised six backpointer calls and both builds produced the same 48,000 PCM bytes. [AVI author](media.c) · [Vive call observer](observe.c)

Each of GCC 13.3 with ASan/UBSan and Clang 18.1 with O3/LTO matched 25,740 stock calls. All 25,155 shortened buffers retained every byte and their result sentinel. The independent mutable-block client matched its byte oracle on 1,274 adjacent and 6,200 dynamically positioned cases. Three `UINT64_MAX` inputs refused. [Native checks](check.c) · [Checked block routines](../../../../core/bench/byte-windows/split-at.vive)

The table gives median time per complete CLI process or isolated operation. Ratios and interquartile ranges use the 24 same-block Vive/stock pairs. The CLI includes process startup, demux and decode. The leaf calls operate on resident data and include Vive's checked C entry. [Full measured rows](results/selected.jsonl.gz) · [Summary for every case](results/summary.json)

| Operation | Vive | Stock | Paired Vive/stock |
| --- | ---: | ---: | ---: |
| Decode 32 frames | 3.358 ms | 3.355 ms | 1.004 [0.984, 1.021] |
| Decode 256 frames | 5.852 ms | 5.863 ms | 1.013 [0.962, 1.042] |
| Repeat 1 byte into 128 | 15.78 ns | 8.36 ns | 1.899 [1.859, 2.023] |
| Repeat 2 bytes into 128 | 16.36 ns | 5.85 ns | 2.792 [2.742, 2.911] |
| Repeat 3 bytes into 128 | 39.32 ns | 8.05 ns | 4.872 [4.809, 5.014] |
| Repeat 17 bytes into 128 | 24.59 ns | 22.70 ns | 1.092 [1.073, 1.100] |
| Repeat 17 bytes into 4,096 | 138.28 ns | 77.92 ns | 1.775 [1.762, 1.800] |
| Repeat 64 bytes into 4,096 | 162.76 ns | 39.38 ns | 4.142 [4.006, 4.170] |

The selected word fill took 0.307, 0.351 and 0.373 times the first implementation's paired time for periods one, two and four. The three-byte fallback took 1.099 times the first version. The checked translation unit's `.text` grew from 290 to 639 bytes. The complete CLI's `.text` was 19,646,687 bytes versus stock's 19,647,381 bytes. This profile remains opt-in. [First source](results/first.vive) · [First measurements](results/first.jsonl.gz)

For the separately writable blocks, medians in ns were Vive/Rust/C++ 4.01/3.19/3.01 at width 8, 4.68/6.35/4.84 at width 64 and 46.00/45.50/46.76 at width 2,048. The Rust and C++ functions check the requested size and use disjoint slices on a valid host buffer. The Vive export also validates the C descriptor and the result pointer. [Rust](../../../../core/bench/byte-windows/split.rs) · [C++](../../../../core/bench/byte-windows/split.cpp) · [Clock](../../../../core/bench/byte-windows/swap-clock.c)

## Author and compiler cost

The two-window call lets an author reuse `exchange` in a 46-token public procedure. The old single-view procedure took 136 tokens. Counting `exchange`, its import and the new public procedure together gives 142. The named `swap_after` API checks the relation between independently supplied positions in one place. A direct overlapping call reports `misuse.vive:21: duplicate slot in call: cannot prove buf[0,width] and buf[0,width] disjoint`, a 28-token diagnostic with its path reduced to the basename. The complete selected FFmpeg file took 640 tokens, including attribution and comments. The simple byte-loop control took 176. Counts use tiktoken `o200k_base` and exclude generated code. [Source and diagnostic counts](results/authoring.json) · [Single-view controls](controls.vive)

Relative to Core `756a4fa71ddbc60a7fbd6a8ba4e8b1a5f60461fd`, the same accepted backpointer and swap controls emitted identical C and took 1.032 and 1.026 times the parent compiler's paired wall time. A one-line arithmetic edit to the control took 5.90 ms versus 5.87 ms from the parent, including a fresh compiler process. Its paired ratio was 1.017 [1.006, 1.036]. The original build checked 5,633 public Lean declarations. The sibling theorem assumes checked call arguments, word values read from one caller frame, valid parent memory and successful child bounds. The native renderer, C compiler and FFmpeg physical buffer contract are separate trust boundaries. [Edit rows](results/edit.jsonl.gz) · [Sibling and retained-guard proofs](../../../../core/Vive/Core/ByteWindows.lean)

## Replay on the owning-export compiler

The sibling-window change was also built on Core `27cf85e1`, which includes owning Rust exports and read-only scalar call arguments. On that base, GCC with ASan/UBSan and Clang 18 with LTO each passed the stock-call, shortened-buffer and swap cases above. The stock, generated and instrumented FFmpeg binaries decoded all 32 MSZH frames to the expected pixels, with 384 observed calls. These are functional results. The timing table records the earlier compiler and products described above.

## Reproduce

Use a stock FFmpeg 8.1.1 build at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` with AVI, MSZH, raw video and libavformat enabled, plus a built Vive Core. Run from this directory. The checker links the generated object into a copy of `libavutil.a` and uses FFmpeg's recorded link recipe. The regular production integration uses the same exported library through the configure option.

```sh
python3 check.py --stock-build "$stock" --native-c "$core/.lake/build/bin/nativeC" --out "$scratch"
```

The timing driver accepts a CLI per arm and a clock binary linked to the generated, stock and ordinary byte-loop implementations. For the first source, copy `results/first.vive` beside `backptr.vive` in an isolated copy of this directory so that its relative import resolves. The optional swap clock links the Rust `-C opt-level=3 -C panic=abort` and C++20 `-O3` objects to the same executable as Vive. The original Linux x86-64 runs used a Xeon Platinum 8573C on logical CPU 92 with sibling 93 reserved, Clang 18.1.3 and Rust 1.95.0. Each case excludes two warmups and retains 24 timed blocks with balanced arm orders. The final file holds 1,128 timed observations and 94 warmups. The host was shared. [Timing driver](measure.py) · [Backpointer clock](clock.c)
