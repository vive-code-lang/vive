# Registered packet filters and indexed Matroska writing

The seven profiles run the registered FFmpeg 8.1.1 filter or application against stock. The direct client reads original media into reference-counted AVPackets, then calls the public send and receive functions and releases every result. Its process CPU clock starts after demux and context initialization. The command jobs include startup, demux, filtering, output and exit. The historical 64 MiB loops, linker comparisons and full recode corpus are linked from the [coverage registry](../../../coverage/ffmpeg-packet-products.json).

## Prepare the filters

Run from the repository root. Set `archive` to the pinned [FFmpeg 8.1.1 source tarball](https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1). Set `cache` to the product directory and `sources` to `$cache/historical/sources`. The historical source snapshots include the registered patches and original build drivers. The AVC review and its original compiler predate their public integration. The staging command reconstructs their scoped source from public Git ancestors and the [retained source differences](recovery/revisions.json), including the [original four-arm CPU observations](recovery/optimized-timing.tsv). The two reconstructed compilers also stage their original runtime headers from public revision `80025b367` and the matching `values.h` differences. The Linux replays of the other caller-local filters used `b5df8260c`. Build the public compiler pins from a Vive clone with public main history through `c6014b6e7`. For a shallow clone, run `git fetch --unshallow origin main` before staging. Each uses the Lean 4.19.0 toolchain specified in its `core/lean-toolchain`. On current macOS, set `MACOSX_DEPLOYMENT_TARGET=14.0` before building with that toolchain. Its default 99.0 deployment target produced a compiler the loader rejected during qualification.

```sh
cache="$(pwd)/.research-cache/ffmpeg"
sources="$cache/historical/sources"
archive="$cache/n8.1.1.tar.gz"
mkdir -p "$cache"
test -f "$archive" || curl -fL https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1 -o "$archive"
builds=/tmp/vive-packet-compilers
for revision in b5df8260c e293808d; do
  mkdir -p "$builds/$revision"
  git archive --output="$builds/$revision.tar" "$revision" core
  tar -xf "$builds/$revision.tar" -C "$builds/$revision"
  (cd "$builds/$revision/core" && lake build nativeC)
done
native_late="$builds/b5df8260c/core/.lake/build/bin/nativeC"
native_indexed="$builds/e293808d/core/.lake/build/bin/nativeC"
```

```sh
support=benchmarks/studies/ffmpeg/packet_products
python3 "$support/build.py" stage h264-compiler h264-annexb hevc-annexb vvc-annexb mjpega jfif jfif-previous imx --sources "$sources"
(cd "$sources/h264-compiler/core" && lake build nativeC)
native_avc="$sources/h264-compiler/core/.lake/build/bin/nativeC"
python3 "$support/build.py" build h264-annexb/stock h264-annexb/vive \
  --sources "$sources" --cache "$cache" --archive "$archive" --native-c "$native_avc"
python3 "$support/build.py" build hevc-annexb/stock hevc-annexb/vive vvc-annexb/stock vvc-annexb/vive \
  mjpega/stock mjpega/vive jfif/vive jfif-previous/vive imx/stock imx/vive \
  --sources "$sources" --cache "$cache" --archive "$archive" --native-c "$native_late"
```

The two JPEG ports share the same stock configuration. The JFIF replay also loads the actual preceding checked product that rebuilt the Huffman prefix for every packet. Each cold command runs in its own process. The archive and compiler are setup inputs, outside the measurement.

Place these external originals under `$cache/historical/samples`, or pass the indicated key with `--input key=/path/to/file`. FFmpeg FATE provides the AVC, HEVC and JPEG inputs. The VVC [source map](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/bsf/vvc_annexb/sources.json) records the MPEG Group revision and original path.

| Input key | File | File bytes | Video packets | Download |
| --- | --- | ---: | ---: | --- |
| h264-annexb | `h264/ps_prefix_first_idr.mp4` | 47,906 | 10 | [Original media](https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/video/h264/ps_prefix_first_idr.mp4) |
| hevc-annexb | `hevc/extradata-reload-multi-stsd.mov` | 5,217 | 4 | [Original media](https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/video/hevc/extradata-reload-multi-stsd.mp4) |
| vvc-annexb | `mpeg/vvc_basic_track.mp4` | 71,989 | 60 | [Original media](https://media.githubusercontent.com/media/MPEGGroup/FileFormatConformance/767a5bcb9fa4841d1b3bb0ca112a6e7d4c6bf067/data/file_features/under_consideration/vvc/vvc_basic_track.mp4) |
| mjpega or jfif | `jpg/george-insect-rgb-baseline.jpg` | 2,627 | 1 | [Original media](https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/image/mjpeg/george-insect-rgb-baseline.jpeg) |
| mjpeg-avi | `mjpeg/mjpeg_field_order.avi` | 725,126 | 3 | [Original media](https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/image/mjpeg/mjpeg_field_order.jpeg) |

The pinned FATE mirror renamed the HEVC, JPEG and AVI files. Save the downloads at the paths in the table. The three AVI packets retain their AVI1 APP0 headers.

The six-picture `imx-six.mov` fixture comes from the original public grader’s MPEG-2 encoder recipe in `c402682fc:ports/ffmpeg/bsf/check.py`. Its 11,992 packet bytes produce 12,112 KLV bytes. The original `imx_probe.c` also runs allocation refusal, reference lifetime, EOF and flush checks.

```sh
python3 benchmarks/studies/ffmpeg/run.py jfif --cache "$cache" --sources "$sources" --rounds 2
```

## Original full filter comparisons

The archived AVC command adds its earlier checked implementation at `c1985a1ad` and the optimized external archive with compiler `c76fe193`. Stage their actual source from the retained differences. The original observations are available for both the [earlier profile](recovery/timing.tsv) and the [four-arm comparison](recovery/optimized-timing.tsv).

```sh
python3 "$support/build.py" stage h264-baseline h264-external-compiler --sources "$sources"
(cd "$sources/h264-external-compiler/core" && lake build nativeC)
external_native="$sources/h264-external-compiler/core/.lake/build/bin/nativeC"
python3 "$support/build.py" build h264-baseline/vive h264-annexb/vive --external \
  --sources "$sources" --cache "$cache" --archive "$archive" --native-c "$external_native"
```

The HEVC, VVC and MJPEG-A historical commands also compare an external archive. Prepare that linkage with the same `--external` option on each port’s `vive` build. The bounded replays use caller-local checked code. The JFIF replay includes its original per-packet and cached caller-local products.

The full 64 MiB filter loops add these originals to the bounded inputs. Save the named files under `$cache/historical/samples`. The AVC, HEVC and VVC command entries request 32 admitted rounds per cell. Their retained timing tables give the observed rounds and arm orders, which are consistent with that target. The original shell transcripts were not retained.

| File | Original |
| --- | --- |
| `h264/twofields_packet.mp4` | [FATE two-field AVC](https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/video/h264/twofields_packet.mp4) |
| `hevc/dv84.mov` | [FATE Dolby Vision HEVC](https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/video/hevc/dv84.mp4) |
| `mpeg/RA_BodeMuseum_inband_ps_1280x720_qp37.mp4` | [MPEG Group VVC with in-band parameter sets](https://media.githubusercontent.com/media/MPEGGroup/FileFormatConformance/767a5bcb9fa4841d1b3bb0ca112a6e7d4c6bf067/data/file_features/under_consideration/vvc/RA_BodeMuseum_inband_ps_1280x720_qp37.mp4) |
| `smjpeg/scenwin.mjpg` | [FATE SMJPEG movie](https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/image/mjpeg/scenwin.jpeg) |

## Prepare the indexed writer

The Linux timing study at `f9a30c072` recorded the indexed application at `304904961` and Core compiler `e293808d`. Use a configured FFmpeg 8.1.1 stock build with its static libraries, `ffmpeg` and `ffprobe`. Enable the file, pipe and fd protocols as well as the MPEG-4 decoder/encoder, PCM S16LE, Matroska, WAVE, rawvideo and data output components. The preparation runs the archived checked application build, records its actual final link and runs the historical control driver. That driver relinks the same application with the native FFmpeg writer and removes the checked writer objects.

The bounded qualification used the following stock build. The original Linux timing study used a full FFmpeg CLI, so its executable size and process timings belong to that configuration.

```sh
upstream="$cache/historical/indexed-mkv/upstream"
stock="$cache/historical/indexed-mkv/stock"
mkdir -p "$upstream" "$stock"
tar -xf "$archive" --strip-components=1 -C "$upstream"
(cd "$stock" && "$upstream/configure" --disable-everything --disable-autodetect \
  --disable-doc --disable-debug --disable-network --disable-ffplay --cc=clang --enable-version3 \
  --enable-protocol=file,pipe,fd --enable-encoder=mpeg4,mpeg2video,rawvideo,pcm_s16le,wrapped_avframe \
  --enable-decoder=mpeg4,mpeg2video,rawvideo,pcm_s16le,wrapped_avframe --enable-parser=mpeg4video,mpegvideo \
  --enable-demuxer=matroska,wav,rawvideo,mov --enable-muxer=matroska,mov,data,rawvideo,pcm_s16le \
  --enable-filter=scale,format,anull,null && make -j6 ffmpeg ffprobe)
python3 "$support/indexed_build.py" stage --sources "$sources"
python3 "$support/indexed_build.py" build --sources "$sources" --cache "$cache" \
  --stock-build "$stock" --native-c "$native_indexed"
python3 benchmarks/studies/ffmpeg/run.py indexed-mkv --cache "$cache" --sources "$sources" \
  --arm stock="$stock/ffmpeg" --rounds 2
```

The short recode uses the original nine-picture 48×32 MPEG-4 fixture plus 18,000 PCM samples. The preflight compares streams, packet clocks and payloads, decoded samples and physical Segment Duration for both sinks. On the seekable checked output it resolves the SeekHead and Cues entries and seeks with stock FFprobe. In the Darwin arm64 qualification, stock FFprobe resolved four entries and sought to both checked keyframes. Each of the six complete outputs was 13 bytes shorter than its archived Linux counterpart. All three arms agreed on packet and decoded media observations within the Darwin replay.
