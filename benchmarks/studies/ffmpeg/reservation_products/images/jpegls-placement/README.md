# JPEG-LS regular-context placement

This study clocks a registered FFmpeg 8.1.1 decoder on four complete JPEG-LS images. `stock` uses FFmpeg’s C adaptive-context update. `prior` uses the ordinary checked update from the `490e676f` port. `vive` adds `always_inline` to the declaration and definition of its private regular-context worker. Each role uses the original registered JPEG-LS codec and the same caller and media inputs. [Historical application study](https://github.com/vive-code-lang/vive/tree/aee1cbbf4e5b9104f01e86ffb385ac1625971a9a/core/bench/optimizer/export-placement)

The resident client reads and clones the compressed packets before its process CPU clock starts. Each repetition opens the decoder, submits and drains the packets, counts frames and bytes, and releases the context. The command measurement takes child user and system CPU around the complete single-thread FFmpeg invocation. The receiver also compares the full raw decoded frame across the three programs before timing. The four frame sizes are 33,792, 33,792, 196,608 and 131,072 bytes. [Original resident and command operators](https://github.com/vive-code-lang/vive/tree/0eca1a3318609495e1375eaadbd357c73805b489/ports/ffmpeg/mjpeg/mjpeg_tables)

| Stream | Resident repetitions | Historical hint / ordinary CPU | Reissued hint / ordinary CPU | Historical command hint / ordinary CPU | Reissued command hint / ordinary CPU |
|---|---:|---:|---:|---:|---:|
| `ilv0_rst.jls` | 12 | 0.911 | 0.913 | 0.962 | 0.959 |
| `ilv1_rst.jls` | 12 | 0.890 | 0.899 | 0.955 | 0.955 |
| `t8c1e0.jls` | 3 | 0.941 | 0.948 | 0.952 | 0.950 |
| `t16e0.jls` | 4 | 0.968 | 0.974 | 0.960 | 0.966 |

The original operator offered 292 triads and admitted 288 on CPU 16 with sibling 17. The first resident cell had four rejected offers. The source-reissued full run admitted 288 of 288 on Xeon Platinum 8573C CPU 36 with sibling 37. Both full schedules admit six triads in each of the six role orders per image and clock. Admission requires at least 90% idle sibling ticks. The source-reissued hinted role took 1.042–1.111 times stock CPU across the eight cells. [Historical trial table](https://github.com/vive-code-lang/vive/blob/aee1cbbf4e5b9104f01e86ffb385ac1625971a9a/core/bench/optimizer/export-placement/results/application-samples.tsv) · [Qualification](qualification.json)

## Run

```sh
./benchmarks/bench study ffmpeg-jpegls-export-placement-clock --history
./benchmarks/bench study ffmpeg-jpegls-export-placement-clock --stage-only --cache "$CACHE"
./benchmarks/bench study ffmpeg-jpegls-export-placement-clock --cache "$CACHE" --cpu "$CPU" --work "$OUT"
./benchmarks/bench study ffmpeg-jpegls-export-placement-clock --cache "$CACHE" --cpu "$CPU" --full --work "$FULL_OUT"
```

The bounded run exercises all eight cells and admits each role order once, for 48 triads and 144 timed children. Add `--out report.json` for the individual CPU times, order, sibling counters and witnesses. `--work` retains the three resident clients, raw decoded outputs and original producer tape. The first live run needs Linux, a physical CPU with an SMT sibling, Lean 4.19, Clang 18, NASM, GNU make and binutils. `--archive` accepts the FFmpeg n8.1.1 source tarball. A prepared `--sdk-root` contains `stock-default`, `contexts-default` and `contexts-root`, each with its FFmpeg/FFprobe programs and linkable FFmpeg build tree. [FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1) · [Registered SDK builder](../../../../core/export_placement/prepare.py)

The receiver downloads `ilv0_rst.jls` and `ilv1_rst.jls` from FFmpeg’s FATE suite and `t8c1e0.jls` and `t16e0.jls` from CharLS 2.4.2. A flat `--media` directory can supply the original files. [FFmpeg FATE JPEG-LS streams](https://fate-suite.ffmpeg.org/jpegls/) · [CharLS conformance streams](https://github.com/team-charls/charls/tree/2.4.2/test/conformance)

## Source and custody

The 15 FFmpeg inputs are restored from public `0eca1a331` plus the original port delta. The 150 Core issuer and runtime inputs are restored from public `fc01098a7` plus the original `499b83af` delta. The original-source nativeC build completed all 275 Lake targets. The public reconstruction reused its matching Lake intermediates and relinked the final 34,700,656-byte executable. The two binaries matched in full. All twelve ordinary and hinted header inputs match the October capture byte for byte, including the 14,785-byte ordinary and 14,847-byte hinted checked bodies. [Source inventory](inputs.json) · [Port delta](operator.patch) · [Issuer delta](issuer.patch)

The qualification first exercised the programs built from the retained headers. It then issued both headers from the restored source, recompiled the four registered decoder/encoder translation units and relinked FFmpeg and FFprobe against the held configured SDK. All four caller object text sections matched byte for byte. The reported caller file sizes were read from the unmodified libavcodec archive members after an initial section dump changed metadata in the cached object copies. The four linked program file and text extents matched, with differences in the linked text bytes. The two source preparations have separate bounded and full timing records. The later `63038a3d` compiler’s pointer-descriptor body belongs to the separate compiler placement study. [Original compiler comparison](https://github.com/vive-code-lang/vive/blob/aee1cbbf4e5b9104f01e86ffb385ac1625971a9a/core/bench/optimizer/export-placement/README.md) · [Source and timing receipts](qualification.json)

The source-host payload `ffmpeg-jpegls-export-placement-linux` retains the reissued programs, all trial groups and complete frame witnesses. The original 17251 capture and its 292-offer tape are in `core-export-placement-products-linux/placement-original`.

