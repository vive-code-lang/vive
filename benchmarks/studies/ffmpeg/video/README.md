# Registered video and image workloads

These receivers run FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, the historical standalone PNG command, or CharLS 2.4.2. The native row and block cases remain available separately. Each receiver checks complete outputs before recording a short comparison. Pass `--rounds 0` for qualification alone. [Video coverage](../../../coverage/video.json)

| Receiver | Timed work and independent evidence |
| --- | --- |
| `png.py inflate` | Inflate the repeating and noisy 512×384 RGBA IDAT streams into a reused 2,049-byte row. Every filtered byte matches the original generator. Twelve warm resets allow no allocation. Stream creation, reset, row reconstruction and file I/O precede the clock. [Packed PNG profiles](../../../../ports/ffmpeg/results/png/packed/README.md) |
| `png.py raster` | The complete original, length-limited, numeric-offset and byte-window renderers process resident filtered rows, including Adam7 geometry and pixel scatter. Twenty grids and truncated/guarded views qualify both link orders. The eight timed grids use 64×48 or 512×384 RGB/RGBA. [Raster code, controls and original timings](../../../../ports/ffmpeg/results/png/windows/README.md) |
| `png.py command` | Stock and four standalone programs read compressed files and write RGBA. The five original inputs include the 156,647-byte FATE `png/01.png`. Source `dee9f2332` is built with its own issuer and with the published `3859745a7` issuer. The offset and window arms use the latter. The original private window compiler and GCC cohorts keep their recorded provenance. [Whole-command matrix](../../../../ports/ffmpeg/results/png/windows/replay.py) |
| `png_registered.py run` | The original public PNG AVCodec client validates every RGBA byte, warms three frames, then sends, receives and releases complete frames. It uses the original eight noisy/repeating, ordinary/Adam7, 128×96/512×384 packets. Stock, the first checked source `9126ce252` and packed source `d3407a784` share FFmpeg and zlib. A corrupt IDAT must fail in each. [Client](../../../../ports/ffmpeg/upstream/png_timing.c) · [Linux receipt](../../../../ports/ffmpeg/results/png/packed/registered-x86_64/metadata.json) |
| `products.py mjpeg-scan` and `jls-scan` | The original registered JPEG/MXPEG and JPEG-LS decoder CPU clocks open, feed, drain and close a codec on preloaded packets. Complete FFmpeg commands include demux and raw output. The stock, bounded-table, ordinary marker/scan and full JPEG-LS selections are built from the public integration. The earlier selections are reconstructed from its FFmpeg patch. [Original JPEG and JPEG-LS trials](../../../../ports/ffmpeg/mjpeg/mjpeg_tables/README.md) |
| `products.py jls-sample`, `jls-state`, `jls-golomb` | Four original files per package compare external and caller-local checked routines. The sample-interleaved study uses the real CharLS decoder because stock FFmpeg returns a black frame for that interleave. Its lossless, near-lossless and restart cases compare every RGB byte. State and Golomb use stock FFmpeg as the independent decoder. [Sample and CharLS](../../../../ports/ffmpeg/mjpeg/jpegls_sample/README.md) · [State](../../../../ports/ffmpeg/mjpeg/jpegls_state/README.md) · [Golomb](../../../../ports/ffmpeg/mjpeg/jpegls_golomb/README.md) |
| `products.py h264-luma`, `h264-chroma`, `h264-conformance`, `h264-callback` | The registered luma and chroma decoders receive five six-packet cuts from the original motion corpus. Luma compares stock SIMD, scalar, packed and four-sample callbacks. Chroma compares stock, the retained 6,036-byte scalar source and packed code. The conformance commands return six frames each from CVMANL2, CAMANL2 and MBAFF. The original direct qpel client alternates installed put/average at all 16 phases, both stride signs, widths 4/8/16 and 8/10/14 bits. It compares all four destination blocks in every class. [Luma](../../../../ports/ffmpeg/h264_mc_luma/fractional.md) · [Chroma](../../../../ports/ffmpeg/h264_mc_chroma/README.md) |
| `idct.py callback` and `decode` | The genuine H264DSP table and FFmpeg portable C controls validate all 34,901 full and 990 DC captures. Each timed class uses 512 records spread over that capture. The original 128-block batches restore inputs outside the clock. The experimental packed DC source is restored from the retained `experimental/packed-row.vive` by its source patch. Whole resident decoders compare the complete original 48-frame Baseline, High and High10 streams. [Source, captures and original timing receipts](../../../../ports/ffmpeg/results/h264-idct/README.md) |
| `nal.py run` | The original FFmpeg probe measures extraction and bit length together. A 24-byte packet, a clean 8 KiB packet and an 8 KiB packet with 40 escapes run under both padding modes. It compares the stock, scalar and packed parsers, including complete payload, position and bit-count results, short views and denied position allocation. [Original six-cell comparison](../../../../ports/ffmpeg/results/h264/README.md) |
| `qtrle.py first` and `selected` | The original registered AVCodec client sends and receives stock-encoded 160×90 and 640×360 literal, repeat, delta, duplicate and mixed traces. The clock includes the three-pixel witness and previous-frame retention/release. Setup, priming and one warm trace precede timing. Complete RGB output from two cycles and the original run/short-view checks qualify the six products. [Original controls, traces and timings](../../../../ports/ffmpeg/results/qtrle/opt/README.md) |
| `packed.py` and `packed_build.py sizes` | Registered ExtractPlanes/AlphaExtract process the ten original combinations of format, filter and resolution. Four frames cycle bytes 0–255 from offsets 3, 23, 48 and 127. A channel sampler checks 165,298,176 output bytes per arm. The resident graph reports its own CPU and wall interval. Every process records separate `wait4` user and system CPU. The ELF receiver measures 27 compiler/optimization/hint row products and reads actual linked program sizes. [Packed-lane study](../../../../core/bench/packed-lanes/RESULTS.md) · [Original product sizes](../../../../core/bench/packed-lanes/results/products.json) |

ExtractPlanes uses the original R20 FFmpeg registration, checked adapters and eight row exports at `918b011b`. The resident client marks thread CPU and wall time around graph work. Its setup selects the available three planes for RGB24 and RGB48. Both historical compiler policies reissue the shipping scalar row to 3,675 bytes of C and 377 bytes of Clang `-O2` text. Two seeds produced 1,280 child samples and 320 balanced four-arm groups with an idle sibling. Stock and checked shipping FFmpeg executables are 6,145,520 and 6,151,472 bytes in this isolated build. The original cumulative release executable was 30,308,824 bytes. [Original source identities and commands](../../../../core/bench/packed-lanes/results/cohort.json) · [Two seeds and rebuilt products](results/packed-r20-exact.json.gz)

The packed-lane qualification also re-emits four H.264 exports, the DefraDB document key and the typed stream action with the release parent and final compilers. All 36 C and object byte counts matched the historical receipt, and each of the 18 parent/final artifact comparisons matched byte for byte. The original 448-byte Surface source lowered to 824 bytes of Core. A separate one-block diagnostic ran 80 registered graph and CLI children and recorded minor and major faults and voluntary and involuntary context switches. [Six export controls](results/packed-exports.json.gz) · [Child resource observations](results/packed-rusage.json.gz)

## Fixtures and products

Run the commands from the repository root. Keep downloaded sources and compiled products in a scratch directory. `media.py` accepts an existing FATE tree and CharLS checkout, or fetches the original files. The five small tracked H.264 motion fixtures were cut from the retained generated streams with pinned stock FFmpeg using `-map 0:v:0 -frames:v 6 -c:v copy -f h264`. The original Baseline, High, High10 and residual captures for the IDCT study are already in Git. [Motion corpus](../../../../ports/ffmpeg/h264_mc_chroma/bench.py) · [Fixture staging and upstream paths](media.py)

```sh
video=benchmarks/studies/ffmpeg/video
scratch=/tmp/vive-video-products
python3 "$video/media.py" --out "$scratch/media" --fetch
python3 "$video/build.py" --stage-sources "$scratch/public-c601"
python3 "$video/build.py" --snapshot "$scratch/public-c601" --cache "$scratch/cache" \
  --archive "$FFMPEG_TARBALL" --ffmpeg-source "$FFMPEG_SOURCE" --core "$CORE" \
  --native-c "$CORE/.lake/build/bin/nativeC" --charls-source "$CHARLS_SOURCE" --cc clang --cxx clang++
python3 "$video/products.py" jls-sample --cache "$scratch/cache" --media "$scratch/media" --rounds 0
```

The JPEG and H.264 motion builder obtains its port inputs from Git at `c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd`. Its staged snapshot can be copied to an execution worker. The two earlier JPEG callback selections use the public FFmpeg 8.1.1 registration. The original private package revisions, recorded timings and new bounded product builds are kept separately.

For historical issuers, export the appropriate `core/` tree with Git and build its `nativeC` target in scratch using the version in `core/lean-toolchain`. These studies use Lean 4.19.0. `PNG_BASE`, `PNG_WINDOW`, `NAL_CORE`, `LANE_PARENT`, `LANE_EXPANDED` and `LANE_FINAL` below refer to those Core directories. The respective revisions are `dee9f2332`, `3859745a7`, `32b6a250d`, `d55f07842`, `d0dc43a13` and `2aac4550c`.

```sh
python3 "$video/png.py" stage --sources "$scratch/png-sources"
python3 "$video/png.py" command-build --sources "$scratch/png-sources" --programs "$scratch/png-programs" \
  --core "$PNG_WINDOW" --native-c "$PNG_WINDOW/.lake/build/bin/nativeC" \
  --previous-core "$PNG_BASE" --previous-native-c "$PNG_BASE/.lake/build/bin/nativeC"
python3 "$video/png.py" command --programs "$scratch/png-programs" --sources "$scratch/png-sources" \
  --stock "$PNG_STOCK/ffmpeg" --fate "$FATE_IMAGES" --rounds 0
python3 "$video/png.py" inflate --reference "$FFMPEG_SOURCE/tests/reference.pnm" --rounds 0
python3 "$video/png.py" raster --sources "$scratch/png-sources" --core "$CORE" --native-c "$CORE/.lake/build/bin/nativeC" --rounds 0
python3 "$video/png_registered.py" build --cache "$scratch/png-codec" --archive "$FFMPEG_TARBALL" --core "$CORE"
python3 "$video/qtrle.py" build --cache "$scratch/qtrle" --archive "$FFMPEG_TARBALL" --core "$PNG_BASE" --native-c "$PNG_BASE/.lake/build/bin/nativeC"
python3 "$video/idct.py" build --cache "$scratch/idct" --archive "$FFMPEG_TARBALL" --core "$PNG_BASE" --native-c "$PNG_BASE/.lake/build/bin/nativeC"
python3 "$video/nal.py" build --cache "$scratch/nal" --archive "$FFMPEG_TARBALL" --native-c "$NAL_CORE/.lake/build/bin/nativeC"
python3 "$video/packed_build.py" build --cache "$scratch/packed" --ffmpeg-source "$FFMPEG_SOURCE" \
  --parent "$LANE_PARENT" --expanded "$LANE_EXPANDED" --final "$LANE_FINAL"
python3 "$video/packed_build.py" sizes --cache "$scratch/packed"
python3 "$video/packed_exports.py" --cache "$scratch/packed-export-controls" --clang clang-18 --gcc gcc-13
```

`FATE_IMAGES` contains FFmpeg n8.1.1's generated `tests/data/images/png/01.png` from `fate-lavf-png`. `PNG_STOCK` is a configured stock n8.1.1 PNG build, such as the `stock` directory produced by `png_registered.py build`. The `stage` modes on the individual historical builders prepare their source input trees for a worker without Git history.

## Worker receipts

The 38 Linux cohorts produced 26,772 observations in 2,028 admitted groups on an Intel Xeon Platinum 8573C. Logical CPU 92 is on physical core 46. Its sibling CPU 93 met the 90% idle requirement in every group. The host used Ubuntu Clang 18.1.3. Each receiver records host and compiler identity, CPU and sibling ticks, actual execution order, every admitted sample and any rejected groups. Three-arm studies run all six orders. Four- and five-arm studies balance every rank twice per seed. The two seed cohorts use 8911 and 31891. Original longer cohorts, architecture-specific controls and hardware measurements retain their own linked receipts.

`collect.py` produces the full raw reports, paired per-cell medians and quartiles, actual per-study warm/command durations and the fresh ELF size measurements. Regrade the published receipt offline with `python3 "$video/collect.py" --samples "$video/results/samples.json.gz" --out "$scratch/regraded"`. Each ratio compares arms inside the same cell and block. The registered decoder, complete command, direct callback and standalone renderer clocks stay separate. [Cohort totals](results/snapshot.json) · [Raw observations](results/samples.json.gz) · [Per-cell paired results](results/paired.json.gz) · [ELF sizes and compiler-policy controls](results/packed-sizes.json.gz)
