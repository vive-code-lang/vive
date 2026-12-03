# Where H.264 decoding runs

FFmpeg binds its H.264 parser and software decoder through their normal public APIs. A registered decoder can call both Surface workers and original FFmpeg code on the same picture. To find what still runs in C, inspect the configured branches and profile a real decode. A reference to a Surface worker in an object file establishes that the compiler linked that worker. It does not establish which branch ran. [Combined build](qualify_avc.py) · [Pinned FFmpeg sources](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec)

## Reproduce a source audit

From the repository root, prepare the compiler and pinned archive. Set `ARCHIVE` to the archive path and `SAMPLES` to the absolute FATE sample directory. The source audit uses Clang and its corresponding `llvm-profdata` and `llvm-cov` tools. Supply `--llvm-bin DIR` to `audit_decode.py` for a specific LLVM installation. [Source and compiler setup](../upstream/README.md#prepare-the-source-and-compiler)

```sh
out=$(mktemp -d)
jobs=$(python3 -c 'import os; print(os.cpu_count())')
python3 ports/ffmpeg/h26x/qualify_avc.py --out "$out/build" --archive "$ARCHIVE" --cc clang
python3 ports/ffmpeg/h26x/test_avc.py --build "$out/build" --out "$out/fate" \
  --samples "$SAMPLES" -j "$jobs"
python3 ports/ffmpeg/h26x/audit_decode.py --codec h264 --build "$out/build/vive" --out "$out/profile" \
  --caller-map "$out/build/vive-roots.json" \
  --sample "$SAMPLES/h264-conformance/CABREF3_Sand_D.264" \
  --sample "$SAMPLES/h264-conformance/MR2_TANDBERG_E.264" \
  --sample "$SAMPLES/h264-conformance/Sharp_MP_PAFF_1r2.jvt" \
  --sample "$SAMPLES/h264-444/444_10bit_cavlc.h264" \
  --pipe "$SAMPLES/h264-conformance/BA1_FT_C.264"
```

The test runner runs the configured upstream H.264 FATE catalog with one decoder thread, three frame threads and three slice threads. Each directory contains the original make log and a per-target verdict. The separate damage probe exercises invalid references and truncated pictures under two FFmpeg error policies. It controls the initial contents of each decoded picture allocation and records the public decoder events and a digest of every frame's visible pixels. This makes it possible to compare frames even when the input leaves some output pixels untouched.

The script recompiles selected FFmpeg translation units into the scratch directory with their configured compiler flags. It links those objects ahead of the ordinary static libraries, checks the decoded frame output, and writes the sample/frame counts to `run.json`. `executed-functions.tsv` identifies the translation unit, source line and entry count. Inspect covered regions or the configured source to distinguish an adapter from an original algorithm. `build/providers.json` records the provider selection for that run. Generated Surface workers in separately compiled libraries and the bodies of platform assembly kernels are outside these C source counts.

## Combined qualification on Apple M5 and Intel Xeon

Both machines built FFmpeg with 83 registered providers. The 46 AVC and shared caller objects imported all 367 expected checked symbols. Their stock counterparts imported zero. Each build passed all 249 upstream AVC FATE cases with one thread, three frame threads and three slice threads. Another 24 paired runs covered damaged references, truncated slices and two error policies. The public decoder clients agreed on every event and all 796 emitted frames when given the same starting contents for each output allocation. With strict error handling, 48 of the 137 frames in `h264refframeregression.mp4` retained pixels from those starting contents. [Build](qualify_avc.py) · [Tests](test_avc.py)

A damaged CABAC macroblock can consume bytes beyond the nominal slice end before FFmpeg reports the damage. The slice decoder borrows the whole picture packet’s allocated RBSP (raw byte sequence payload). A standalone reader has only its own input and padding. On a truncated lossless 4:2:2 stream, checked and original macroblock syntax, slice decoding and binary arithmetic agreed in all five tested configurations on both machines. A separate emulated big-endian PowerPC64 comparison matched all 124 elementary streams and 13,655 emitted frames. Three streams produced no frame in either decoder. [Arithmetic reader](hevc_cabac/README.md)

The M5 source profile on this build instrumented 57 C objects. All 674 frame checksums matched, with 1,356 entered function/translation-unit records. The checked raw demuxer handled five stream headers and 1,664 partial reads. The parser adapter handled five opens and 2,389 packet feeds. All 640,294 calls to the generic rectangle fill entered its registered adapter. These observations update the corresponding entries in the earlier profile below. [Raw packet worker](../rawformat/demux/packet.vive) · [Source profiler](audit_decode.py)

## Earlier 78-provider source profile on Apple M5

On November 17, 2026, we profiled a Clang build of FFmpeg 8.1.1 with 78 registered providers. Four files and one stdin stream exercised CABAC, CAVLC, field pictures and 10-bit 4:4:4. With one decoder thread, the instrumented build matched the ordinary build on all 674 frame checksums. The 45 codec and demuxer objects produced 1,260 entered C function/translation-unit records. Most of the frequently entered functions projected FFmpeg data into checked workers.

| Component | What ran |
| --- | --- |
| Input and parser | Surface scored the four raw inputs requiring format detection. Forced Annex B stdin bypassed probing. Surface split access units and NALs, unescaped RBSP, parsed parameters and SEI, and maintained timestamps and frame assembly. The generic libavformat raw-video header and partial packet reader ran in C (5 and 1,653 calls). The separate `raw-demux` provider implements them and was absent from this 78-provider selection. The generic AVCodecParser context still iterated the parser registry, allocated and released ownership, and invoked callbacks in C. [Raw probes](raw_probe/README.md) · [Shared raw demuxer](../rawformat/demux) |
| Pictures, fields and slices | Surface allocated and selected pictures, negotiated format, started fields, managed reference pictures and thread-state copies, parsed slice headers, and scheduled macroblocks. The C slice-header entry still initialized three deblocking fields before calling the checked filter-parameter worker. The 782 field-start and 1,113 slice-decode calls entered C bridges that immediately dispatched to Surface. [Slice context](avc_slice_context/README.md) · [Slice decode](avc_decode_slice/README.md) |
| Entropy decoding and shared caches | The CABAC and CAVLC macroblock drivers used checked workers, including the 219,339 CAVLC macroblocks and 1,399,124 calls through the C residual wrapper. The 203,191 nonzero-count writebacks also dispatched to Surface. The native `fill_rectangle` primitive still selected a byte/word replication shape and wrote cache rows, 42,828 times from CABAC and 597,466 from CAVLC. `get_chroma_qp` was a direct lookup in the PPS table. [CABAC](avc_cabac/README.md) · [Original rectangle helper](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/rectangle.h) |
| Reconstruction, filters and error recovery | Surface supplied motion compensation, intra prediction, transforms, weighted pixels, deblocking, edge emulation and the shared concealment engine. Frequent native calls included signed-stride span construction, reference indexing and invoking the chosen DSP callback. Concealment needs damaged pictures to exercise recovery. Its separate tests compare surviving pixels, error maps, macroblock callbacks and thread waits across eleven codecs. [Pixel DSP](avc_pixel_dsp/README.md) · [Shared concealment](../error_resilience/README.md) |

Since this snapshot, the [public parser provider](../parser_clock/README.md) has taken over registry search, parser context lifetime and dispatch. The updated provider matched stock for 35 fragmented streams across eight codecs on M5 and Xeon, including repeated EOF calls that release buffered FLAC frames.

The checked readers still use FFmpeg's GetBitContext to preserve the native cursor. The frequent C calls to report its extent or advance its position are visible in the profile. The original Exp-Golomb functions recorded in the earlier slice-header build did not appear in these five decodes.

We also ran the other four streams with three frame threads and three slice threads. The instrumented build matched all 1,318 frame checksums across those eight decodes. The decoder entered both thread-context update callbacks 717 times apiece. On the PAFF sample, both stock and registered FFmpeg emitted all 15 matching frames with ordinary error handling. With three frame threads and `-xerror`, both stopped on the same corrupt-frame diagnostic after two frames (exit 183). Three slice threads completed all 15 frames in both error modes.

## Boundaries outside the software sample

FFmpeg still supplies AVFrame and buffer-pool objects, memory allocation, logging, thread waits and AVIO. Its platform layers expose CPU prefetch and hardware decode APIs. Hardware command submission belongs to those APIs. The codec-specific parameter packing and reference mapping that FFmpeg performs before submission are separate porting work. The experiment disabled hardware acceleration and did not exercise an encoder, a metadata bitstream filter, every chroma/depth combination or every malformed stream.

The original source profile recorded a base H.264 DSP table before the registered workers replaced its entries. Fully configured builds now install the checked transform, weighting and edge-filter callbacks directly. Partial configurations retain the selected native callbacks. The change removed 124 original callback bodies from the compiled DSP object on M5 and Xeon. Its native text fell from 96,283 to 39,573 bytes on M5 and from 131,420 to 48,216 bytes on Xeon. Compiling an assembly or portable kernel into libavcodec does not show it processed pixels. Constant scan and dequantization tables can also appear in the archive without adding native control flow. Direct pixel differentials and checks of the registered callbacks complement the instrumented software decode. [AVC pixel DSP](avc_pixel_dsp/README.md) · [AVC CABAC](avc_cabac/README.md)
