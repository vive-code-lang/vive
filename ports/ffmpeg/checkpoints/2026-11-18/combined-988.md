# FFmpeg 8.1.1 with the Surface providers

At [451d9f652d](https://github.com/vive-code-lang/vive/commit/451d9f652deca892c712e3b9ecdf8dcef554b2b9), three clean stock/Vive build pairs produced `ffmpeg`, `ffprobe` and `ffplay`. Each pair ran the same software FATE targets against the same samples. All six make processes exited 0, every selected target passed, and the target-by-target comparisons found zero differences. All stock registry names are present. The additional `vp8_vive` name selects the Surface VP8 raster decoder explicitly.

| Host and configuration | Installed provider packages | Archives | Objects importing Vive | Imports | FATE passes per arm |
|---|---:|---:|---:|---:|---:|
| Apple M5 Max | 988 | 1,014 | 903 | 6,666 | 5,392 |
| Xeon Platinum 8573C | 987 | 1,013 | 940 | 7,053 | 5,395 |
| Same Xeon with Rockchip MPP | 987 | 1,013 | 942 | 7,065 | 5,395 |

Each configuration includes five units compiled together with their provider. A package installs a group of workers. The import columns count actual FFmpeg caller objects and their references to checked entry points. The [earlier 969-package build](README.md) describes the integration of the retained providers and the [November 17 checkpoint](../2026-11-17/QUALIFICATION.md) records the previous 481-package build.

## Which work now runs in Surface?

- The registered [JPEG 2000 decoder](../../jpeg2000/decoder/) uses Surface for codestream headers, tile and frame control, geometry and MQ decoding. Both hosts matched 144 CLI comparisons. The session probe sent 1,092 packets through the public decoder, including damaged streams, and matched 546 pictures and 221 errors. The explicit VP8 decoder matched all 61 conformance streams.
- [MPEG picture search](../../mpegvideo/frame_search/) selects prediction modes and vectors for the prepass, P and B pictures. The probe compared 455 prepass, 5,165 P and 5,936 B decisions plus all output bytes across 24 encodes per host. [Rate control](../../rate_control/) matched the packet and pass-log bytes of 24 streams. The metric probe matched 84 encodes, including different distortion functions. Optimized assembly remains available through FFmpeg's native dispatch.
- Surface now handles [libx264 picture preparation](../../h26x/x264/), [libvpx encoder configuration](../../libvpx/) and [OpenH264 adapters](../../h26x/openh264/). The external libraries perform compression. Tests exercised 17 x264 option profiles, 249 libvpx packets including alpha, HDR and two-pass sessions, and 36 OpenH264 encodes with 528 decoded frames. The libvpx corpus comparison also matched returned frame properties, pixels and failures on ten inputs.
- [Filter graph negotiation](../../avfilter/graph_driver/), [psychoacoustic clipping](../../avfilter/psychoacoustic_clip/), [RNNoise](../../avfilter/rnn_denoise/), [waveform](../../avfilter/video_waveform/) and [V360](../../avfilter/v360/) are registered. Preserving the order of the pitch seed calculation fixed the RNNoise gain drift on M5. Both hosts now match 3,696,000 bytes of internal state and PCM over 240 frames. Waveform matched 150 outputs and four refusals. V360 matched 166 outputs and nine refusals.
- [Format context operations](../../avformat/context_core/), [ID3 readers and writer](../../avformat/id3/), [HLS sample encryption](../../avformat/adaptive/hls_sample/), [S/PDIF framing and extraction](../../spdif/) and [DES](../../avutil/des/) run through the combined tools. S/PDIF matched 46 mux outputs and 173,368,320 carrier bytes. [SHA](../../avutil/sha/) shares streaming logic with the standard library and DefraDB. Each arm matched 11,214 independent digests. The portable and native streaming tests passed on both hosts.
- The Linux Vulkan device and frame path matched stock for 24 NV12 frames (552,960 bytes per arm) through Mesa llvmpipe. Host probes checked Vulkan formats and H.264 reference lists. The SDK probes checked AV1 VDPAU/NVDEC submissions and 72 RKMPP sessions in each direction with simulated device calls. Physical accelerator execution remains unmeasured.

The [combined media acceptance driver](https://github.com/vive-code-lang/vive/commit/a82d3ab1c3) passed nine multi-component pipelines on each host using the same binaries. The driver now accounts for workers linked directly into programs, instruments the active PNG decoder, and tests FLAC refusal under default and explicit compression. The archived `media.json` contains the per-pipeline results. The original driver failures are in `media.log` and `media-recheck.log`.

## Native runtime

The [registered benchmark](../../upstream/registered_timing.py) links a client against each configured product. It preloads six frames from `crew_cif.nal`, ITU JPEG 2000 images or a generated digest input. Each session uses one thread. The table gives median microseconds per frame or digest across six rounds with alternating execution order. Graph/codec setup has its own clock in the raw results. Filters warm up for six frames, decoding for one picture, and encoding includes drain. Ratios below 1 favor Vive. Functional probes above compare complete outputs separately from the timed observations.

| Operation | M5 stock | M5 Vive | Ratio | Xeon stock | Xeon Vive | Ratio |
|---|---:|---:|---:|---:|---:|---:|
| v360/near | 27.465 | 73.097 | 2.66× | 24.632 | 27.847 | 1.13× |
| v360/linear | 156.340 | 307.424 | 1.97× | 166.618 | 175.021 | 1.05× |
| v360/cubic | 569.174 | 1327.951 | 2.33× | 465.243 | 463.715 | 1.00× |
| v360/atlas | 324.115 | 815.323 | 2.52× | 391.760 | 408.281 | 1.04× |
| waveform/lowpass | 416.333 | 1053.222 | 2.53× | 737.472 | 1871.639 | 2.54× |
| waveform/flat | 1611.278 | 2854.556 | 1.77× | 5017.889 | 6840.972 | 1.36× |
| waveform/acolor | 557.806 | 1553.556 | 2.79× | 1953.750 | 3263.278 | 1.67× |
| waveform/row | 389.583 | 808.521 | 2.08× | 635.542 | 1604.917 | 2.53× |
| encode/mpeg2video | 468.817 | 957.600 | 2.04× | 602.508 | 1636.083 | 2.72× |
| encode/mpeg4 | 702.192 | 1326.375 | 1.89× | 761.100 | 1889.925 | 2.48× |
| jpeg2000/baseline | 1329.850 | 1939.850 | 1.46× | 1985.225 | 3018.400 | 1.52× |
| jpeg2000/high-throughput | 718.600 | 1453.750 | 2.02× | 1509.650 | 2675.850 | 1.77× |
| sha160/36 | 0.083 | 0.032 | 0.39× | 0.140 | 0.073 | 0.52× |
| sha160/1531 | 1.670 | 0.726 | 0.44× | 2.154 | 1.057 | 0.49× |
| sha160/65536 | 64.808 | 29.459 | 0.45× | 80.106 | 42.671 | 0.53× |
| sha256/36 | 0.137 | 0.027 | 0.20× | 0.249 | 0.071 | 0.28× |
| sha256/1531 | 2.942 | 0.507 | 0.17× | 5.307 | 1.086 | 0.20× |
| sha256/65536 | 117.810 | 20.296 | 0.17× | 212.659 | 44.059 | 0.21× |
| sha512/36 | 0.244 | 0.174 | 0.71× | 0.501 | 0.309 | 0.62× |
| sha512/1531 | 2.175 | 2.291 | 1.05× | 3.407 | 3.442 | 1.01× |
| sha512/65536 | 87.649 | 82.278 | 0.94× | 129.398 | 140.006 | 1.08× |

The [packed motion change](https://github.com/vive-code-lang/vive/commit/0e3c536a8f) shares pixel arithmetic and keeps the architecture-specific metrics selected by FFmpeg. Against [the immediately preceding product](https://github.com/vive-code-lang/vive/commit/3683616756091eb47965898d133537c6549bb6b0), MPEG-4 fell from 10.30 to 1.15 ms/frame on M5 and 14.85 to 1.86 ms/frame on Xeon in the dedicated encoding run. With FFmpeg CPU features disabled the same comparison was 9.97 to 3.35 and 14.87 to 8.53 ms/frame respectively. The M5 MPEG-4 profile places 877 of 2,511 samples inside EPZS motion search. For high-throughput JPEG 2000, 878 of 2,530 samples include inverse wavelet decoding and 750 include HT cleanup. These are inclusive samples within the Vive product. Profiling the matching stock stages would establish which accounts for the excess time.

V360 linear remapping fell from 985 to 175 µs/frame on Xeon and 539 to 307 µs/frame on M5 against [the earlier row implementation](https://github.com/vive-code-lang/vive/commit/ce236398820795b7f299c0b7b814dc1f9f1e313e). The remaining M5 gap centers on the row sampler. Waveform's lowpass projection still takes about 2.5 times stock on both hosts. The raw reports include all 21 timed cases, per-round samples, setup clocks, both prior build receipts and the M5 call stacks.

## Open correctness and source coverage

The strict [StereoTools probe](../../avfilter/stereotools/check.py) exits 0 on M5 and 1 on Xeon. An 81-pair diagnostic with signed zeros, infinities and NaNs produced 47 differing pairs in mode 0 on Xeon. Rebuilding just the stock filter with Clang's SLP vectorizer disabled changed the same 47 pairs and matched Vive in that mode. Mode 6 still differed on six pairs against that control. The strict test and its failure log are retained.

A libvpx packet comparison initially failed under load on M5. VP8 realtime chooses its search effort from elapsed time when `cpu-used` is positive. With a simulated clock, two stock runs produced transcripts of 741,965 and 747,722 bytes. Fixing the VP8 search effort produced identical 741,965-byte transcripts at both clock rates. The [probe correction](https://github.com/vive-code-lang/vive/commit/f6f6c30785) passed the packet, ROI and corpus checks against the original binaries on both machines. Both attempts are in the archive.

The [definition audit](../../definition-audit.md) compared preprocessed primary C function bodies in the configured builds, excluding the FATE-only DCT reference object. On M5, 12,502 bodies are identical to stock, 1,876 changed in place and 8,057 are absent from their original file. On Xeon with MPP the respective counts are 15,350, 1,893 and 8,319. Both translation-unit scans completed with zero parse errors. Standalone public-header parsing encountered 26 and 24 diagnostics across the paired builds. A removed body can move into a C adapter, and an unchanged function can call Surface. Substantial implementations remain in upstream C, including MOV reading/writing, MPEG-4 decoding and filter pixel loops. The archived `definitions/source-queue.csv` lists the source files and registry roles to guide the next port.

## Reproduce

Follow the [paired build guide](../../upstream/media.md) with the revision above, `--profile builtin --mode both --ffplay --gpl` and the pinned FFmpeg 8.1.1 archive. Make SDL2, libbs2b, x264, libvpx 1.15.2 and OpenH264 2.6.0 discoverable with pkg-config. M5 used Apple Clang 21.0.0. Xeon used Clang 18.1.3, NASM, Vulkan headers 1.4.321, VA-API 2.20, VDPAU 1.5 and NVCodec headers 13.0.19. The third configuration added MPP 1.3.10. The software selector excludes one hardware target per arm.

```sh
python3 ports/ffmpeg/upstream/fate/run.py --suite software --samples "$SAMPLES" \
  --stock "$OUT/stock" --vive "$OUT/vive" --out "$OUT/fate" -j "$JOBS"
python3 ports/ffmpeg/upstream/registered_timing.py "$OUT/stock" "$OUT/vive" \
  --samples "$SAMPLES" --report "$OUT/timing.json"
python3 scripts/artifacts.py restore ffmpeg-811-combined-988 --from release
```

Use `--case encode --previous "$PRIOR/vive"` for the motion comparison, adding `--portable` to disable optional FFmpeg CPU features. The [raw archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/ffmpeg-811-combined-988-20261118.tar.gz) restores under `combined-988/{m5,xeon,xeon-mpp}` with build receipts, manifests, object inventories, per-target FATE tables and probe logs.

All 159 files (29,880,368 bytes uncompressed) restored from the release and compared byte for byte with the originals.
