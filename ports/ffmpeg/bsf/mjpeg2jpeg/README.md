# AVI1 Motion JPEG to JFIF

The registered `mjpeg2jpeg` filter validates the SOI and optional APP0 length, replaces the old prefix with a JFIF header and four baseline Huffman tables, and retains the original compressed tail. Vive borrows the tables from FFmpeg's JPEG codec, checks the views and writes the marker bytes. The filter owns the input packet and the allocated output. FFmpeg supplies the packet API, properties and logs. The original allocation error survives through the checked filter.

Original FFmpeg 8.1.1, the external checked archive, and the two caller-local builds matched on 43 public contexts, 87 inputs, 19 invalid packets and four forced allocation or property failures. The clients read all 64 published packets after closing the filter, including properties and 1,131,937 payload bytes. Two builds requested local exports at `b27f42ba` but still called the external archive. At `6ef41fbc`, Clang 18 and GCC 13 ASan/UBSan both have zero unresolved Vive functions in the registered object. The separate archive configuration imports all three.

Fourteen genuine films and images gave 40 file, pipe and explicit image-pipe forms. All 31 successful forms matched, covering 179 packets, 3,595,709 elementary bytes, 3,618,066 QuickTime bytes and 24,321,430 decoded bytes. A second filter pass emits another Huffman segment. Both arms produced the same 3,670,889 elementary bytes after applying the filter twice. Nine standalone JPEGs need explicit image-pipe framing on stock and Vive. The adjacent upstream `fate-mjpeg-ticket3229` exercises decoding.

Changing only the Vive APP0 skip changed the original three-packet filtered AVI stream from 716,251 to 716,248 bytes. The first difference was at byte 440. Changing the JFIF version changed byte 12. Changing the chroma AC table ID changed byte 261. Each also changed the corresponding public packet. Omitting the allocated output discard failed the compiler's ownership join. Guard-page runs covered all 65,536 APP0 lengths, 327,729 length decisions, ten exact writes and 4,410 refused short destinations with each compiler.

| Original input | Local filter / stock, median (IQR) | Complete FFmpeg / stock, median (IQR) |
| --- | ---: | ---: |
| Baseline JPEG, 2,627 bytes | 1.157 (1.136–1.178) | 0.996 (0.983–1.014) |
| SMJPEG movie, 565,097 bytes | 1.117 (1.100–1.146) | 1.001 (0.991–1.008) |
| Field-order AVI, 725,126 bytes | 0.991 (0.968–1.003) | 0.989 (0.965–1.004) |

CPU 6 ran the three stock/archive/local arms in rotating order. At least 24 groups per cell passed the 90% SMT-idle threshold. Each direct trial replayed the original packets until it had processed at least 64 MiB. Whole-command trials emitted the elementary stream. The current checked packet writer rebuilds the identical 440-byte prefix for every input. [Profiles, source counts and controls](linux.json) · [Individual timing rows](timing.tsv)

Use the FFmpeg archive at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Run `build.py stock` and `build.py vive --local-exports` with `--archive`, `--out` and `--core`. Run `check.py` on both products and `controls.py` on the selected one using `mjpeg/mjpeg_field_order.avi`. The shared `../mjpegadump/products.py --filter mjpeg2jpeg` compares the original media. Link `bounds.c` with the generated archive and the stock `libavcodec/jpegtables.o` to repeat the protected-buffer checks.
