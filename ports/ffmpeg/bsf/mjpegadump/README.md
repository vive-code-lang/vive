# QuickTime Motion JPEG-A

Use `mjpegadump` to add the QuickTime Motion JPEG-A APP1 record to JPEG packets. Vive scans each packet for its quantization, Huffman, baseline-frame and scan markers. It writes the 46-byte QuickTime APP1 directory and moves a packet that already has one. The checked filter owns both the input and its speculative output. FFmpeg supplies allocation, reference transfer, property copying and logging. A failed allocation or property copy returns the original filter's invalid-data status.

The original FFmpeg 8.1.1 source is `libavcodec/bsf/mjpega_dump_header.c`. Its configure component is `mjpega_dump_header`. An initial build passed the public name and omitted the registered filter. The five corrected stock/external profiles use the actual component name. At `ea9a18ff`, builds that requested local exports generated the header but still called the archive. At `6ef41fbc`, Clang 18 and GCC 13 ASan/UBSan build the three checked roots into the registered object. The separately built external object imports all three. [Profiles and source counts](linux.json)

Each selected build matched stock on 93 public contexts, 186 inputs and all 164 retained packets. The client read 1,114,404 payload bytes after closing the filter and forced six real allocation or property-copy failures. Deleting the speculative output discard failed the ownership join. Editing the quantization or scan offset changed bytes 29 or 45 in the real filtered AVI. Changing the existing-header signature grew its twice-filtered elementary stream from 715,123 to 715,255 bytes.

Fourteen original films and images gave 40 file, pipe and explicit image-pipe forms. All 31 successful forms matched, including 179 packets, 3,528,201 elementary bytes, 3,550,558 QuickTime bytes and 24,321,430 decoded bytes. Stock and Vive both failed to auto-probe nine standalone JPEG pipes. Explicit image-pipe framing succeeded on all twelve JPEGs. The upstream `fate-mjpeg-ticket3229` verifies MJPEG decoding. The registered-filter evidence comes from the actual remuxes and AVBSF clients.

At `28177385`, the same Vive procedure computes the field size for allocation and for the APP1 directory. Native code only enforces the size that an AVPacket can hold. Changing the field overhead from 44 to 45 enlarged a public packet from 78 to 79 bytes and the three-packet AVI elementary output from 715,123 to 715,126 bytes. Two Clang builds and a GCC ASan/UBSan build each matched the upstream outputs, allocation failures, ownership and media checks above. [Field-size results](policy-linux.json)

| Original input | Local filter / stock, median (IQR) | Complete FFmpeg / stock, median (IQR) |
| --- | ---: | ---: |
| Baseline JPEG, 2,627 bytes | 0.415 (0.410–0.417) | 0.989 (0.963–1.018) |
| SMJPEG movie, 565,097 bytes | 0.679 (0.664–0.687) | 0.996 (0.974–1.014) |
| Field-order AVI, 725,126 bytes | 0.993 (0.971–1.005) | 1.008 (0.988–1.019) |

The three-arm stock/archive/local comparison rotated all six orders, ran on CPU 6 with SMT 7 parked and admitted at least 24 groups per cell. Each direct group replayed the original packet sequence through the public filter until it had processed at least 64 MiB. Each whole-command trial emitted the elementary stream. [Individual timing rows](timing.tsv)

For reproduction, use the FFmpeg archive at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and a built Core compiler/runtime. The measured compiler was `7337ecfd`. Build the filter with `build.py stock` and `build.py vive --local-exports`, supplying `--archive`, `--out` and `--core`. Run `check.py` on both products, `products.py` on the original files, and `controls.py` on the selected product and `mjpeg/mjpeg_field_order.avi`. Supply `SAMPLES` to upstream FATE.
