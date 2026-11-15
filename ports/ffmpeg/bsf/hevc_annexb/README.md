# HEVC MP4 to Annex B

Select `hevc_mp4toannexb` to convert HEVC configuration and length-prefixed packets to Annex B. Vive reads the hvcC array counts and NAL lengths, accepts VPS, SPS, PPS and both SEI array types, and writes four-byte start codes. An initial scan ends at the first IRAP picture. If its packet already carries parameter sets, the converter inserts the cached header before the first such set. Otherwise it inserts the header at the IRAP. AVC and HEVC share the checked prefix, length and copy operations. Each codec retains its own header, packet and insertion rules. [HEVC wire code](wire.vive) [Shared framing](../nal_framing.vive)

The checked filter tracks the detached input packet, the output being grown, and the staged configuration. Native FFmpeg owns `AVPacket`, `AVCodecParameters`, reference allocation, properties and padding. The HEVC filter has no independent cache to clear on flush or close. Native `AV_PKT_DATA_NEW_EXTRADATA` stays attached to the output. Production is `791357c5`. The public API and source controls are `c4d1dd06` and the final media runner is `9b3084a6`. [Ownership](filter.vive) [FFmpeg adapter](hevc_annexb_adapter.h) [Results](results.json)

Four independent stock/Vive pairs used Clang 18.1.3 release or GCC 13.3.0 ASan/UBSan, with external or caller-local checked functions. Each matched 212 public contexts, 307 sends, 371 receives, 209 retained packets and 10,621 payload bytes, including real grow, reallocation and property-copy failures. Five source changes altered the real FFmpeg output or public trace. The compiler rejected both attempts to abandon an owned resource. Each pair passed the native `fate-hevc-bsf-mp4toannexb` reference and the adjacent MOV extradata-reload and input-BSF targets. The original H.264 package also passed its 296 contexts, five FATE targets and 14 MOVs after adopting the shared helpers. Its Clang registration object retained identical `.text` bytes and text relocations. [API cases](check.py) [Source controls](controls.py) [Original media](media.py)

The seven HEVC originals emitted 217 packets and 4,267,900 identical Annex B bytes. Six decoded completely. The truncated `two_first_slice.mp4` returned `AVERROR_INVALIDDATA` on packet 35 in both filters. The strict downstream decoder produced 30 identical frames before the error. Across the corpus, six complete default decodes plus this strict prefix account for 831,665,664 matching rawvideo bytes per pair. In 12 stock-versus-stock default decoder trials on the identical damaged elementary stream, eight differed, with the first difference at byte offset 93,682,464 or later. The per-arm results retain the ordinary decoder length and first differing byte separately.

The original 5,217-byte multi-stsd MOV changes hvcC on packet three. Both filters emitted packets of 2,192, 31, 1,999 and 35 bytes. The 109-byte new configuration survived filter and input destruction in a retained copy. Native decoding of the original container returned all planes of four matching frames at heights 128, 128, 256 and 256, totaling 147,456 bytes. The extracted raw Annex B stream has no packet side data and decoded to four 128×128 frames, totaling 98,304 bytes. When the registered filter ran directly before the native decoder, both FFmpeg programs decoded the first two frames and reported invalid NAL sizes for the last two. The test compares the returned 49,152 bytes and both diagnostics literally after normalizing log addresses.

## Public Clang build

The maintained caller-local FFmpeg build and stock build matched all 212 registered API contexts. The four source-release/Git and ordinary/DVD configurations also matched in 2,544 stock, external and caller-local context executions. This run exercised 320 file/pipe commands with three original FATE movies and a three-frame HEVC MP4 encoded from R210 input.

The multi-stsd MOV changes configuration on packet three. All implementations produced four packets of 2,192, 31, 1,999 and 35 bytes. The retained third packet still carried 109 bytes of new configuration after filter destruction. The checked raw muxer selected the checked converter, yielding 4,257 bytes. Disabling IRAP insertion in Vive and native C produced the same 4,089-byte stream. Stock and Vive both decoded two 128×128 and two 128×256 frames from the container. The elementary stream has four 128×128 frames in both implementations. On the damaged two_first_slice input, each filter emitted 34 packets and rejected packet 35 with AVERROR_INVALIDDATA. The strict decoder returned exit 183 with the same 93,312,000 picture bytes in two independent stock runs and both checked programs.


## Original Clang timing

The F89 FFmpeg port team measured converter source `791357c5` against upstream FFmpeg n8.1.1 (`239f2c73`) with Clang 18.1.3. The external build used Core `c76fe193`, and the caller-local build used Core `4b93b7f5`. The team recorded this run in `400441ff`. [Original builds and measurements](results.json)

| Measurement | Four-frame multi-stsd | 100-frame Dolby Vision |
| --- | ---: | ---: |
| Caller-local public filter, CPU relative to stock | 1.021× | 0.992× |
| External public filter, CPU relative to stock | 1.051× | 0.997× |
| Caller-local complete FFmpeg command, CPU relative to stock | 0.994× | 1.002× |

The in-process measurement replayed original packet lists for at least 64 MiB per arm. The complete command read the actual MOV once per run. All 162 three-arm rounds rotated and reversed the run order on CPU 4. The table retains the original 135 admitted rounds: 118 recorded at least 90% idle ticks on sibling 5, while 17 short-command rounds recorded no sibling ticks. Sibling activity was unobserved in those 17 intervals. [Every timed round](timing.tsv)

Build `stock` and `vive` with `build.py`, passing the pinned 8.1.1 tarball, Core tree and an output directory. Use `--local-exports` with Core `4b93b7f5`. The external archive also works with Core `c76fe193`. `check.py` takes `--build` and `--work`. Use `media.py --samples <FATE-root> --file <MOV>`, adding each supplied corpus file. `controls.py` takes the production `--source`, `--core` and original `--film`. Run the shared `../h264_annexb/bench.py --codec hevc` with the named programs and original MOVs. [Build](build.py)
