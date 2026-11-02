# PCX encoder and decoder

Run the original public AVCodec client and FFmpeg commands against stock, corrected C, the previous checked codec and the selected checked codec. Six workloads also replace only the two PCX callbacks and their provider archive in the selected FFmpeg build. The retained packet or decoded frame must match byte for byte before timing.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build pcx \
  --archive /path/to/n8.1.1.tar.gz --cache /tmp/vive-ffmpeg --cc clang-18 --jobs 8
./benchmarks/bench study ffmpeg-port-pcx --cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-port-pcx --cache /tmp/vive-ffmpeg \
  --job git-encoder-rgb24 --rounds 8 --warmups 1 --artifacts /tmp/pcx-rgb
python3 benchmarks/studies/ffmpeg/reservation_products/images/pcx/profile.py \
  --cache /tmp/vive-ffmpeg --artifacts /tmp/pcx-instructions
```

Cold preparation needs a Linux C toolchain, pkg-config, GNU Make, binutils and Lean 4.19.0. It builds the shared historical Core compiler once. The instruction profile additionally uses Valgrind. Fetch the tagged FFmpeg source from the [8.1.1 Git release](https://github.com/FFmpeg/FFmpeg/archive/refs/tags/n8.1.1.tar.gz). To prepare the official distribution too, add `--arm git --arm official --tool official-archive=/path/to/ffmpeg-8.1.1.tar.xz`. [FFmpeg release](https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz)

Job names start with `git-` or `official-`. The three `encoder-` jobs use RGB24, PAL8 and MONOBLACK. The four `decoder-` jobs cover compressed and uncompressed RGB, packed four-bit rows and four one-bit planes. The five command jobs are `encode-file`, `encode-pipe`, `decode-file`, `decode-pipe` and `vsynth-file`. The pipe jobs use real OS pipes. The vsynth job generates the original upstream frames with FFmpeg’s own videogen. Both distributions expose every shape.

The fast run preserves the original 640-pixel row width and its 63-byte RLE runs, reducing height to 96 and callback repeats to eight. PAL8 retains its 641-pixel padded row. Complete encode uses three frames and vsynth uses two. Select a job such as `git-full-encoder-rgb24` to recover 640×360, 32 callbacks, twelve rawvideo frames and thirteen vsynth frames where applicable. Resident operation time covers send/receive and release. Whole-command time starts at process launch. The runner records the complete qualification output and writes timed command output to the null device.

Select `git-initial-encoder-rgb24` or any corresponding `initial-` job to include the initial b7007e8e codec alongside the cache repair and the selected driver. `initial-full-` restores the original dimensions and repeat count for that comparison.

The source snapshots preserve the initial b7007e8e port, the cc0ed7c7 cache repair and the 369e0053 checked driver. Three ordered patches stage only the required project sources from public Git. The earlier uncommitted whole-payload, inlining and projected-row experiments have their original observations and accepted-group denominators in the history record. The two installed callbacks and their same-object relink have live public-source replays. [Historical measurements](history.json) · [Build and source roles](study.json) · [Fresh qualification](qualification.json)

The original Core and test-client contributions use the project license. The PCX port and upstream-derived patches retain their original FFmpeg notices. The public stager includes the project license and the FFmpeg license directory with each recovered port.

The Linux layout diagnostic links the previous and selected registrations against the same SDK. It places `pcx_encode_frame` and `vive_pcx_pack_line` at the same addresses in both programs and repeats the comparison at four alignments. All packets are compared with stock. The shipped selected/previous wall ratio was 1.233×. The four matched-address ratios were 0.941×, 0.997×, 1.003× and 0.997×. The separate instruction profile identifies the checked RLE work against stock. The independent six-round confirmation measured 1.201× in the shipped layout and 0.991–1.061× at the matched placements. [Qualified placements](qualification.json) · [RGB24 performance issue #173](https://github.com/vive-code-lang/vive/issues/173)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/images/pcx/layout.py --cache "$CACHE" --out /tmp/pcx-layout
```
