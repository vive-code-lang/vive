# Where HEVC decoding runs

FFmpeg’s `hevc` parser and software decoder call Surface through their ordinary packet, frame and thread interfaces. The table follows one picture from its input packet to the output queue.

| Stage | Checked Surface work | FFmpeg boundary |
| --- | --- | --- |
| Packet and configuration | NAL splitting and unescaping, hvcC records, parameter sets, reference lists, slice headers and entry offsets | AVIO, packet storage and `GetBitContext` cursor |
| Picture setup | Parameter-set transitions, tile table sizes and initialization, reference-picture selection, recovery, ownership changes and output order | Allocation, reference counts, per-frame metadata and threading primitives |
| Each coding-tree block | Serial and wavefront traversal, CABAC, coding units, intra/inter prediction, residual decoding, transforms, deblocking and SAO | Typed views of the frame planes, signed strides and FFmpeg DSP callback signatures |
| Presentation | Picture completion, decoded hashes, film grain, Dolby Vision RPU parsing, cropping and view selection | AVFrame, side data, queue and decoder API |

[Packet split](nal_packet) · [Slice grammar](hevc_slice_header) · [Tile setup](hevc_tiles/setup.vive) · [Rows and wavefront](hevc_entry) · [Reference management](hevc_refs) · [Pixel reconstruction](hevc_dsp) · [Dolby Vision](dovi)

## Reproduce the checks

The [focused builder](qualify_hevc.py) configures the stock and Surface executables with the same software decoder, filters, protocols and bitstream filters.

From the repository root, prepare the compiler and pinned archive. Set `ARCHIVE` to the archive path and `SAMPLES` to the absolute FATE sample directory. The source audit uses Clang and its corresponding `llvm-profdata` and `llvm-cov` tools. Supply `--llvm-bin DIR` to `audit_decode.py` for a specific LLVM installation. [Source and compiler setup](../upstream/README.md#prepare-the-source-and-compiler)

```sh
out=$(mktemp -d)
python3 ports/ffmpeg/h26x/qualify_hevc.py --archive "$ARCHIVE" --out "$out/build" \
  --samples "$SAMPLES" --cc clang
python3 ports/ffmpeg/h26x/audit_decode.py --codec hevc --build "$out/build/vive" --out "$out/profile" \
  --caller-map "$out/build/vive-roots.json" --threads 4 --thread-type frame --thread-type slice --map 0:view:all \
  --sample "$SAMPLES/hevc-conformance/AMP_A_Samsung_4.bit" \
  --sample "$SAMPLES/hevc-conformance/WPP_C_ericsson_MAIN10_2.bit" \
  --sample "$SAMPLES/hevc/alpha.mp4" --sample "$SAMPLES/hevc/pico-mv-hevc.mp4" \
  --sample "$SAMPLES/mov/dovi-p81.mp4" --sample "$SAMPLES/hevc/tiles_nodeblock.hevc" \
  --pipe "$SAMPLES/hevc-conformance/SAO_A_RExt_MediaTek_1.bit"
```

The caller map includes the shared CBS, Dolby, format and AVUtil objects in the profile. The audit writes `run.json`, `executed-functions.tsv`, `combined.profdata` and `coverage.lcov` in the output directory. `llvm-cov show "$out/profile/ffmpeg-hevc-profile" -instr-profile="$out/profile/combined.profdata" --show-branches=count` displays annotated source for that run. [FFmpeg pin](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

## What ran

On November 17, 2026, a pinned FFmpeg 8.1.1 stock build and one combined candidate each exited zero with all **189** reports passing under `fate-hevc` on Apple M5 Max with large tests and frame threads enabled. The focused builder enabled 105 Vive provider options, including the Dolby Vision MPEG-TS, ISO media and metadata services. All 515 expected caller-to-Surface imports matched across 60 configured FFmpeg objects. The additional bitstream-filter and protocol options exercise DTS/PTS reordering, Annex B conversion, multiview stream switching and AFD/time-code metadata. [Upstream test definitions](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/hevc.mak)

| Independent comparison | Result |
| --- | --- |
| Dolby Vision profiles 5, 7, 8.1 and 8.4 in MOV/MP4 | All 131 decoded frames and their public metadata matched. 121 carried Dolby metadata. All 3,894 valid and malformed RPU histories matched stock. |
| Dolby Vision MPEG-TS descriptors | 1,248 descriptor histories matched, including 82,818 observed bytes and three real PMT records with dependency PIDs. |
| HEVC configuration and sample muxing | 1,924 calls produced exactly the same results and 22,026 trace lines. |
| PPS tile-table initialization | 2,033,352 bytes of geometry tables, allocation masks and statuses matched. A second probe refused allocations individually. All 86,052 bytes of partial state and cleanup matched across 132 histories, including 117 refusals. |

[Dolby comparison](dovi/check.py) · [MPEG-TS comparison](../avformat/dovi_ts/check.py) · [Muxer comparison](hevc_mux/check.py) · [PPS table comparison](hevc_tiles/check.py) · [Allocation failures](hevc_tiles/tests/alloc_faults.py)

Clang instrumented 65 C objects in this same candidate. The same seven streams ran with frame threads and slice threads, including a piped 12-bit elementary stream, Main 10 wavefront, tiles, alpha, multiview and Dolby Vision. All 14 instrumented runs matched the ordinary candidate’s frame checksums, across 510 output-frame observations. The per-function table names the executed source. The LCOV report records which sides of each mapped branch ran. [Source audit](audit_decode.py)

The final run recorded 1,706 C and header functions. In FFmpeg’s HEVC source directory, 29 came from `cabac.c`, 13 from `hevcdec.c`, seven from `ps.c`, one each from `dsp.c`, `pred.c` and `parser.c`, and three from inline parameter/SEI helpers. The adapters and shared FFmpeg libraries account for the rest. The registered progress-frame adapter received 3,113,245 waits for reference frames. The most frequent shared function recorded in an original FFmpeg header was its bit-cursor accessor. The sole observed AArch64 C function was the common video-DSP initializer that installs FFmpeg’s prefetch callback. The profile uses atomic counters across frame and slice workers.

The measured build reported `ff_hevc_cbf_luma_decode` in FFmpeg’s `cabac.c` because its wrapper selected the context slot before calling the Surface arithmetic decoder. The current [transform syntax](hevc_cabac/syntax.vive) selects the slot as well. An upstream slice-extension condition also appears in the instrumented `hevcdec.c` with an empty compiled body. The Surface slice tail reads and validates the extension. A native function name or branch count alone does not identify the implementation of the codec operation. [CABAC binding](hevc_cabac) · [Slice tail](hevc_slice_header)

The public adapters project FFmpeg’s representations into checked workers. The following boundaries were present in the measured build.

| Adapter | What its executed C branches do |
| --- | --- |
| Motion compensation | Lend the reference, destination and scratch views. Surface computes the halo and signed-stride windows and orders prediction and composition. [Motion windows and stages](hevc_mc/motion.vive) · [Buffer binding](hevc_mc/hevc_mc_adapter.h) |
| Residual reconstruction | Lend the coefficient and destination planes and publish diagnostics. The Surface block procedure orders dequantization, transform, cross-component prediction and output. [Residual block](hevc_residual/block.vive) · [Plane binding](hevc_residual/hevc_residual_adapter.h) |
| Shared VUI syntax | Publish the fields indicated by a mask produced by the checked parser. An absent field retains its FFmpeg value. [VUI adapter](vui/vui_adapter.h) |
| Picture and tile buffers | Map each selected field to its FFmpeg allocator or refpool. Surface controls sizes, allocation order, partial failure and publication. [Picture arrays](hevc_arrays) · [Tile tables](hevc_tiles/setup.vive) |

Clang source coverage measures C and header execution in instrumented objects. Optimized assembly, QSV, VideoToolbox and unexercised branches require separate evidence.
