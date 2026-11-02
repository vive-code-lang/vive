# Registered Netpbm endian maps with the original public Core compiler pair

The default decodes the original 64×48 PGM16 and 960×540 PPM16 with stock, the held Core compiler and the selected compiler. It times both the resident AVCodec decoder and the complete file command. `--all-jobs` restores all six original geometries, including the two 8-bit controls, and their pixel, packet and endian-map observations. The `schedule.py` command below replays the original admitted orders and repetition counts.

On the Xeon Platinum 8573C the prepared default took 2.78 s and the complete registered job set took 8.07 s. Both selected packet tapes, dense frames and complete file streams matched the preceding full run byte for byte. [Output and timing checks](scope-qualification.json)

The original public Core experiment compares stock FFmpeg with the 635a2d49 and 0ffd8d3e Core issuers. The three programs use FFmpeg n8.1.1. The resident client times repeated registered AVCodec send/receive calls and checks the complete frame before and after the loop. The file command records native child CPU and wall time and checks every returned pixel.

The source replay ran 288 original admitted orders, 4,608 native children and 16,282,080 frames on a Xeon Platinum 8573C, with 36 separate calibration observations. At 960×540, median resident CPU was 40.80, 406.12, 39.01 µs per gray16 frame for stock, the held compiler and the selected compiler, respectively. The corresponding RGB48 medians were 197.51, 1221.94, 197.89 µs. [Original and fresh cell results](qualification.json) · [Fresh native samples](../../../../../results/2026-11-02-history/evidence/ffmpeg/registered-netpbm/netpbm-endian-maps.json.gz)

The four 16-bit inputs span 64×48 and 960×540 P5/P6. Two 960×540 8-bit controls complete the twelve resident and whole-file cells. Stock, the original f4f5 port and both public Core issuers each decode 1,980 preflight frames across 16 P1–P6 streams and return 37,476,096 bytes. A separately instrumented candidate counts 256 admitted gray16 map calls over 1,572,864 input bytes and 227 RGB48 calls over 4,184,064 bytes. The two 8-bit controls record zero calls.

The raster C source grows from 26,046 to 26,530 bytes. Its Clang 18 `.text` grows from 4,507 to 4,987 bytes and its GCC 13 `.text` grows from 4,478 to 4,862 bytes. Complete unstripped FFmpeg `.text` grows from 2,233,003 to 2,233,483 bytes. All eight extents match the original. The header and plane C units are byte-identical. The builder configures the original `libvive_pnm_decode` registration and replaces its archive at the original link position. [Original public study](../../../../../../core/bench/byte-map/NETPBM-RESULTS.md)

## Replay

Use Clang 18, Lean 4.19.0, the FFmpeg n8.1.1 Git source archive and the original 196,668-byte `lena.pnm` from the FFmpeg FATE sample root. The raster size study also uses GCC 13.

```sh
rsync rsync://fate-suite.ffmpeg.org/fate-suite/lena.pnm "$WORK/lena.pnm"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage netpbm-endian-maps --repo . --sources "$WORK/sources"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build netpbm-endian-maps --sources "$WORK/sources" --cache "$WORK/products" --archive "$FFMPEG_ARCHIVE" --cc clang-18
python3 benchmarks/studies/ffmpeg/run.py port-netpbm-endian-maps --sources "$WORK/sources" --cache "$WORK/products" --input lena="$WORK/lena.pnm" --artifacts "$WORK/bounded" --cpu 78 --rounds 2 --warmups 0
python3 benchmarks/studies/ffmpeg/reservation_products/images/netpbm-endian-maps/schedule.py --sources "$WORK/sources" --cache "$WORK/products" --lena "$WORK/lena.pnm" --artifacts "$WORK/full" --cpu 78
```

The fresh full replay uses the original fixed work and admitted orders and records sibling activity on the ordinary worker. The historical cohort retains its reserved-sibling acceptance decisions. Vive source uses the project license. FFmpeg source and patch context use the upstream license, and its registered build uses the original version-3 setting. The FATE image is an external input.
