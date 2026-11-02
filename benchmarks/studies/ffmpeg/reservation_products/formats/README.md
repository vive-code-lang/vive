# Registered FFmpeg format measurements

These receivers link actual FFmpeg 8.1.1 format registrations, bitstream filters, parsers and programs from two independent upstream sources, the official release and Git revision `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Each preparation restores the selected Vive modules from public Git and the retained source changes. The compiler roles identify the original issuers. Clang 18 or GCC compiles the linked C translation units. The native C++ and Rust comparisons are separately registered cases.

| Study | Original port revision | Timed operation and operand |
| --- | --- | --- |
| [AV1 format probes](av1) | `9ff32dd7` | Six original low-overhead OBU streams, each probed at 2 KiB and full length. The registered callback returns one score per stream. |
| [AV1 Annex B packets](av1) | `36edd34d` | Open twelve readers before timing, then call the registered packet reader through EOF for 320 packets. AVIO supplies 7- or 4,096-byte chunks. |
| [AV1 raw packets](av1) | `29088934` | Open and drain six low-overhead OBU streams, returning all 160 packets. The file and nonseekable inputs use 32,768- and 997-byte read schedules. |
| [AV1 sequence reader](av1) | `8f7d742b` | Time the installed sequence-field reader and extract-extradata filter separately. Compare every field of the 145 original sequence records and all 90 filter outputs. |
| [Stream specifiers](stream-specifiers) | `3959f7df` | Call the public AVFormat matcher and FFTools parse/match routines in six measured configurations. The original corpus has 3,059 selectors, 11 streams, three programs and three stream groups. Separate FFmpeg and FFprobe jobs produce complete framecrc and CSV output for 3- and 64-stream inputs. |
| [MPEG program-stream mux](mpegps-mux) | `9b503186` | Count the marked writes and trailer for MPEG, VCD, VOB, SVCD and DVD, using 35 or 560 chronological MPEG-1 video and MP2 audio packets. The original stock, repaired C and checked arms emit complete wire buffers. |
| [Nintendo packet dispatch](nintendo-packet-dispatch) | `0a98cf40` | Call the installed seek, read and unref operations 1 or 32 times on BRSTM, BCSTM and BFSTM recordings over file and resident AVIO. Compare the stock, previous and selected readers. The separate native packet-size and offset-sort cases exercise narrower operations. |
| [Vividas packet delivery](vividas-format) | `8e29d96d` | Open, drain and close the complete 2,124,924-byte Casino Royale sample and the 5,789-byte declared-mono operand. The 4,282-packet Casino run retains an AVPacket past close. Independent qualification covers actual file/pipe PCM output and allocation/refusal observations. |
| [QuickTime horizontal field of view](mov-horizontal-fov) | `8c927433` | Count opening the original Apple spatial initialization and first media segment, and separately count the registered trailer and AVIO flush. The original upstream pair totals 831,011 bytes. Compare all output bytes and the held first packet. |
| [Argonaut CVG packets](argo-cvg-packets) | `3a9ebd4d` | Count registered reads and writes at 16 and 65,536 bytes, irregular writes and a carried checksum. The complete witness includes the wire, packet data, callbacks and retained state. |

## Build and run

From the repository root, build a receiver on Linux with Python 3, Lean 4.19.0, Clang 18, GNU make and Valgrind for the marked instruction studies. The preparer accepts local copies of both public FFmpeg archives.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build argo-cvg-packets \
  --cache /tmp/vive-format-study --sources /tmp/vive-format-sources \
  --archive /path/to/n8.1.1.tar.gz --tool official-archive=/path/to/ffmpeg-8.1.1.tar.xz \
  --cc clang-18 --jobs 8
./benchmarks/bench study ffmpeg-port-argo-cvg-packets --cache /tmp/vive-format-study
```

Use the product family `av1-formats` to prepare all four AV1 records. The coverage registry supplies the selected job names for each public study. A direct invocation of `python3 benchmarks/studies/ffmpeg/run.py port-argo-cvg-packets --cache /tmp/vive-format-study --job git-write-carry-65536` runs another individual original shape. Every run performs full-output qualification before timing. [Registered study IDs and original source paths](../../../../coverage/ffmpeg-reservation-formats.json)

The retained Xeon Platinum 8573C results contain 100 jobs and 856 measured observations. AV1 and stream-specifier measurements used the smaller GCC SDK. MPEG-PS, Nintendo, Vividas, QuickTime and CVG used Clang 18 and real marked Callgrind regions. Their process wall time includes Valgrind startup and has a different scope from guest instructions. The original AV1 studies also measured larger built-in and DVD FFmpeg configurations. The archived AV1 writer at `d6cf41fa` checked 1,984 AVIO calls and 24 containers and reported conformance.

## Inputs and licensing

The AV1 and Nintendo receivers retrieve the original public FFmpeg FATE recordings. The Vividas receiver retrieves the complete public FFmpeg sample and carries its small, authored mono fixture. The MOV receiver retrieves Apple's original `Variant_5` spatial media. The stream-selector fixture contains the original short three-stream input. Media generation and retrieval happen during preparation.

The MPEG-PS fixtures preserve the original 53,856-byte and 871,444-byte NUT operands, including packet bytes and timestamps. The original source encoded thirteen 176×144 frames from FFmpeg FATE `4xm/version1.4xm` with the FATE chorus-noise PCM, then repeated the decoded short period to generate the longer input. The measured larger job reads 560 packets. Re-encoding the exact public source with another FFmpeg configuration changed video payloads, so the receiver restores both lossless packet tapes. [Original public 4XM sample](https://fate-suite.ffmpeg.org/4xm/version1.4xm)

Vive's original benchmark and receiver code uses Apache 2.0 with the LLVM exception. Retained FFmpeg source, patch context and derived modules keep their stated upstream terms, including LGPL 2.1 or later where marked. The public media retain their source attribution and terms. [Project licensing](../../../../../docs/licensing.md)
