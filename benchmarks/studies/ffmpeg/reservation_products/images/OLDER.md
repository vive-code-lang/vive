# Registered image and video products

These studies rebuild FFmpeg 8.1.1 and the checked source at each historical comparison point. The catalog in `benchmarks/coverage/ffmpeg-older-registered.json` names the input jobs, measurements and replay commands. `qualification-older.json` separates Linux runs of the public source from runs of restored historical executables. The full child and marked-operation samples are in `benchmarks/results/2026-11-02-history/evidence/ffmpeg/registered-older/`.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build rawvideo-encoder \
  --archive /path/to/n8.1.1.tar.gz --tool release=/path/to/ffmpeg-8.1.1.tar.xz --cc clang-18
python3 benchmarks/studies/ffmpeg/run.py port-rawvideo-encoder \
  --rounds 2 --artifacts /tmp/vive-rawvideo-registered
```

`--cache` and `--sources` select the product and source directories. Supply a previously downloaded FATE file through the input named in the family driver. `--arm NAME=/absolute/program` replays a restored product, and `--job` selects a measured operation. Use an empty directory for `--artifacts`. Whole-command results retain child wall, CPU, user and system time. A registered timer or Callgrind region records its own boundary and denominator.

| Study | Operation and observed work |
| --- | --- |
| `alias-pix` and `alias-pix-byte-fill` | Six marked registered decoder/encoder calls and file/stdin decode and re-encode on the original FATE PIX images. The byte-fill study compares the ordinary checked source, shared singleton fill and the decoder-local control across the original 40 curve cells and four local cases. |
| `netpbm-controller` | Six registered decoders, two AVParser streams and twelve complete FFmpeg children per whole-command transport. The parser checks every returned packet and the decoders check every active output byte. The fixture builder uses the upstream `vsynth1` PGM and the real FATE Lena image. |
| `rawvideo-encoder` and `rawcodec-row-strategies` | Prepare three aligned AVFrames from the real r210 film before timing `avcodec_send_frame`, `avcodec_receive_packet`, sampling and packet release. The seven original work units include ordinary RGB, tagged YUV2 and 64-bit ARGB. The four-arm row study measures the historical row-at-a-time, selected-row and fused alternatives. |
| `rawvideo-callback` | Transcode the three film frames through FFmpeg at 31×17, 320×180 and 1280×720. The named `raw_encode` marker includes packet allocation, copying and tagging. The original allocator client separately checks 104 direct/public calls per FFmpeg origin, including short or aliased buffers and guard-page behavior. |
| `cyuv-films` | Decode the genuine 150-packet CYUV film and the 25-packet Aura file, including its truncated last packet. Each eight-pass registered job and both complete FFmpeg transports check the independently decoded active pixels. `cyuv-films/profile.py --cache CACHE --artifacts OUTPUT` counts one full pass at each linked decoder, layout, plane, disjointness and row symbol. |
| `cyuv-stride` | Generate the original 20 CYUV/Aura packets for five geometries, then decode each with shared or separate AVFrame planes. Compare stock FFmpeg, checked C, the historical parent and shipping Rust disjointness functions and independent C++. A separate qualification wrapper records plane and equal-pitch calls. |
| `loco-films` | Decode the real five-frame GBRP film and three-frame YUV422P film. The resident opens and demuxes before its registered frame loop. |
| `vcr1-decode`, `vcr1-byte-lowering` and `vcr1-four-row` | Decode all 128 ATI VCR1 packets into YUV410P. Registered timings, file/stdin commands and one-pass symbol profiles preserve their separate scopes. The byte-lowering study changes one four-byte addition in the issued row, and its two deliberate markers count changed luma and untouched chroma on all three routes. The four-row study compares the released checked row with the proposed band source. |

The measured artifact always names its source and scope. A restored cumulative FFmpeg binary and a newly configured narrow build can have different whole-file sizes, call counts and process clocks while producing the same complete media. Marked guest work is reported separately from elapsed time. The historic FFmpeg jobs use their own C registration as the native baseline. The CYUV stride study additionally has the two real Rust issuers and the original C++ geometry control.

The FATE media remain external test inputs. FFmpeg source and patch context retain their upstream notices and license terms. Vive-authored adapters, source snapshots and independent receivers use the project license. The recipes generate encoded products, synthetic packets and compiler output in the selected cache. The pinned upstream tag and test definitions identify the program and original sample names. [FFmpeg n8.1.1](https://github.com/FFmpeg/FFmpeg/tree/n8.1.1) [FFmpeg FATE](https://fate.ffmpeg.org/) [Vive licensing](../../../../../docs/licensing.md)

The VCR1 packed-byte addition control reduces whole registered callback instructions while changing the branch-miss count. The CYUV/Aura full-film profile places most checked instructions in `vive_cyuv_row` on both films. [ATI VCR1 packed addition #212](https://github.com/vive-code-lang/vive/issues/212) [Registered CYUV/Aura film decode #213](https://github.com/vive-code-lang/vive/issues/213)

The prepared default and full scopes, output checks and command times are listed in the [registered image measurements](DEFAULTS.md).
