# Preparing registered FFmpeg inputs

The source recipe, SDK cache and input media are separate. Use the same `--cache` and `--sources` directories for preparation and execution. A fresh preparation builds the native programs from the public Vive history and pinned FFmpeg source. A repeat uses those programs and measures the registered operation. All 44 selections can be prepared from the public Vive history, upstream media and the tools listed here.

From a canonical Vive checkout, use a Git history containing the public base revisions listed in the study manifest. A shallow clone can fetch the listed bases or use `git fetch --unshallow origin`. Install Lean 4.19.0/Lake, Clang and Clang++ 18, GNU Make and FFmpeg’s native build dependencies. Install Valgrind for selectors that collect Callgrind instructions. The existing guides describe the remaining family-specific tools. [Shared product builder](README.md) · [Image builds](images/README.md) · [Registered video builds](video/README.md) · [Filter builds](filters/README.md).

```sh
cache="$PWD/.research-cache/ffmpeg-registered"
sources="$cache/historical/sources"
archive="$cache/n8.1.1.tar.gz"
mkdir -p "$cache"
curl -fL https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/refs/tags/n8.1.1 -o "$archive"

family=smc-encoder
prepare=benchmarks/studies/ffmpeg/reservation_products/prepare.py
python3 "$prepare" stage "$family" --repo . --cache "$cache" --sources "$sources"
python3 "$prepare" build "$family" --repo . --cache "$cache" --sources "$sources" \
  --archive "$archive" --cc clang-18 --jobs 8
./benchmarks/bench study "ffmpeg-port-$family" -- --cache "$cache" --sources "$sources"
```

Families comparing both upstream editions also use the official FFmpeg 8.1.1 release. The builder fetches it, or an offline build can pass `--tool release=FILE` for the older AVI/movie image products and `--tool official-archive=FILE` for the filter SDK. Build every default actor, including proof or prior-observer executables when the family registers them. A cache containing only an old FFmpeg command can omit these clients. [Official source archive](https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz).

## External media and generated fixtures

The online receivers fetch the original media below. To prepare offline, copy the upstream files to the named local paths and pass the overrides to the same study. Keep original media under its distribution terms. In the table, `$fate` mirrors the [FFmpeg FATE directory](https://fate-suite.ffmpeg.org/), and `$samples` mirrors the [FFmpeg sample archive](https://samples.ffmpeg.org/).

| Families (prefix `ffmpeg-port-`) | How to obtain the original input |
| --- | --- |
| `alias-pix`, `alias-pix-byte-fill` | Fetch `aliaspix/first.pix` and `aliaspix/firstgray.pix`. Pass `--input media="$fate/aliaspix"`. The receiver constructs the original length-boundary run packets. |
| `sgi`, `sgi-repeat`, `sunrast`, `sunrast-literals`, `targa`, `targa-bulk` | The foundation manifests give each local filename and its full FATE URL under `sgi/`, `sunraster/` or `targa/`. The builder fetches the originals and generates the deterministic source pixels. Offline, pass the directory containing the manifest’s local filenames as `--input media=DIR` to build and run. The repeat/literal/bulk recipes prepare their own foundation. [SGI](images/sgi/study.json) · [Sun raster](images/sunrast/study.json) · [Targa](images/targa/study.json). |
| `xwd-tight`, `pcx` | XWD unpacks the project’s retained X.Org window fixtures during preparation. PCX regenerates its 640×96 rows and palettes. Build the complete PCX family for its matched prior observer. [XWD](images/README.md) · [PCX](images/pcx/README.md). |
| `cyuv-films`, `cyuv-row-packing`, `cyuv-stride`, `cyuv-stride-paired`, `cyuv-stride-allocator` | Use `--input media="$fate"` for `cyuv/cyuv.avi` and `auravision/SOUVIDEO.AVI`. The film selector also accepts `cyuv=FILE` and `aura=FILE`. The paired and allocator jobs regenerate their original geometries from the staged source. Point `--sources` at that same stage. |
| `loco-films`, `loco-predictors`, `vcr1-decode`, `vcr1-four-row`, `vcr1-byte-lowering`, `cljr-codec`, `wnv1-readers`, `wnv1-stripped` | Use `--input media="$fate"`. The receiver reads `loco/pig-loco-rgb.avi`, `loco/pig-loco-0.avi`, `vcr1/VCR1test.avi`, `cljr/testcljr-partial.avi` or `wnv1/wnv1-codec.avi` for the selected codec. Its staged pixel/packet grader supplies the original output check. [Original media operations](images/OLDER.md). |
| `rawvideo-callback`, `rpza-encoder`, `smc-encoder` | Use `--input media="$fate"` for `r210/r210.avi`, `rpza/rpza2.mov` and `smc/cass_schi.qt`. RawVideo accepts `r210=FILE`. The encoders accept `film=FILE` and derive the faststart MOV for stdin with the prepared stock program. A supplied `faststart=FILE` is also supported. [Bounded and full image scopes](images/DEFAULTS.md). |
| `audio-fades`, `biquad-signed`, `frame-metadata`, `silencedetect`, `supercut` | Get `audio-reference/luckynight_2ch_44kHz_s16.wav` and `audio-reference/chorusnoise_2ch_44kHz_s16.wav`. Pass the corresponding `--input luckynight-wav=FILE` or `--input chorusnoise-wav=FILE` to preparation and execution. Fades uses both, Supercut uses chorusnoise, and the other three use luckynight. Silencedetect builds the float input and separate registered proof clients. |
| `text-subtitles` | Use `--input fate="$fate"`. The default file job reads `sub/PJS_capability_tester.pjs`. The full selection also reads `sub/SubViewer1_capability_tester.sub` using Windows-1250. The held decoder jobs generate their own packet sequences. [Text subtitle receiver](subtitles/plain/README.md). |
| `h264-deblock` | The five 512-record edge tapes ship in the checkout. The original FATE filenames, byte extents and named film overrides are in the media table. The stock program derives the Annex B input from the MP4 with `h264_mp4toannexb`. [Media table](video/h264-deblock/media.json) · [Edge fixtures](video/h264-deblock/fixture-provenance.json). |
| `prores-alpha`, `prores-aw`, `prores-ks` | Alpha’s `runs16` and `short8` MOVs ship with the study. Its two longer films are named in the FATE clip table. AW/KS generate raw encoder frames and use `prores/Sequence_1-Apple_ProRes_422_Proxy.mov` for the CLI. Pass `--input encoder-movie=FILE` to use a local copy. For stdin, the stock program copies the packets into the original fragmented MOV. Both source builds reproduced all 115,592 bytes from the upstream 115,291-byte file. A ready `encoder-stream=FILE` is optional. [Alpha clip table](video/prores-alpha/clips.json) · [Encoder input recipes](video/README.md). |
| `v210`, `fourxm-copy` | v210 uses `v210/v210_720p-partial.avi` with `--input movie=FILE`, then regenerates the original planar and packed rows. 4XM fetches `4xm/version2.4xm` and `4xm/dracula.4xm`. Its version-1 film comes from the pinned public mirror in the manifest. Use `version1`, `version2` and `dracula` for local overrides. [4XM sources](video/fourxm-copy/study.json). |
| `vc3-decoder`, `vc3-weights`, `vc3-packet-reader` | The film overrides `hr`, `444`, `interlace` and `tall` use FATE’s `dnxhd/dnxhr_cid1274.dnxhr`, `dnxhd/dnxhr444_cid1270.mov`, `dnxhd/dnxhd100_cid1260.mov` and `dnxhd/prefix-256x1536.dnxhr`. The final film is the original 184,320-byte tall prefix. The parser derives its event tapes through the public packet reader. [Film mappings and packet callers](video/additional.py). |
| `vp6`, `vp6-diagonal`, `vp56-vector` | The public mapping names the FATE EA, VP5, Flash and alpha films, and the two sample-archive sources for Gondor and Casino Royale. The registered client dumps the compressed packet tape before decoding. Casino’s Vividas-to-AVI copy also needs an FFmpeg build with that demuxer and the AVI muxer, available on PATH or via `--input vividas-ffmpeg=FILE`. A named `.pkt` override reuses a complete pre-dumped tape. [Exact upstream URLs and extraction](video/additional.py) · [Diagonal decoder](video/vp6-diagonal/README.md). |

For example, the SMC file can be obtained independently of the SDK. Keep the FATE directory layout when using the shared media-root override.

```sh
mkdir -p "$fate/smc"
curl -fL https://fate-suite.ffmpeg.org/smc/cass_schi.qt -o "$fate/smc/cass_schi.qt"
./benchmarks/bench study ffmpeg-port-smc-encoder -- --cache "$cache" --sources "$sources" \
  --input media="$fate"
```

The ProRes AW/KS stream reconstruction and complete output comparisons are retained with their normal command scopes. [Measured pipe input and output grades](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/prores-pipe-input.json.gz).

A developer who needs only the default jobs can run each command without `--all-jobs`. Use that option to restore every original job, or pass `--job NAME` for an individual callback, resident decoder or complete command. The numeric receiver records identify those boundaries separately.
