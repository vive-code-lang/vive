# Registered Netpbm decoding with the original FFmpeg port compiler donor

The default decodes the original 64×48 PGM16 and 960×540 PPM16 with stock and both original compiler treatments. It times both the resident AVCodec decoder and the complete file command. `--all-jobs` restores all eight original P5/P6 geometries and their full-stream pixel observations. The `schedule.py` command below replays the original admitted orders and repetition counts.

On the Xeon Platinum 8573C the prepared default took 2.71 s and the complete registered job set took 8.87 s. Both selected packet tapes, dense frames and complete file streams matched the preceding full run byte for byte. [Output and timing checks](scope-qualification.json)

The original FFmpeg port experiment compares stock FFmpeg with the f4f5a67e port and its 7d2aa2ec compiler donor. The three programs use FFmpeg n8.1.1. The resident client times repeated registered AVCodec send/receive calls and checks the complete frame before and after the loop. The file command records native child CPU and wall time and checks every returned pixel.

The source replay ran 480 original admitted orders, 6,660 native children and 46,593,000 frames on a Xeon Platinum 8573C, with 48 separate calibration observations. At 960×540, median resident CPU was 40.88, 364.19, 39.53 µs per gray16 frame for stock, the held compiler and the selected compiler, respectively. The corresponding RGB48 medians were 202.77, 1090.74, 202.68 µs. [Original and fresh cell results](qualification.json) · [Fresh native samples](../../../../../results/2026-11-02-history/evidence/ffmpeg/registered-netpbm/netpbm-endian-donor.json.gz)

The eight P5/P6 inputs cover gray8, gray16, RGB24 and RGB48 at both 64×48 and 960×540. The original cohort measured 503 triads and admitted 480, with 30 groups per resident or CLI cell. Its 6,885 measured native children include all attempted groups. The fresh run verifies every admitted order and frame count. FFprobe checks each of the 24 original preflight packet counts and codec names. [Original trials](original/groups.jsonl.gz) · [Original pilots](original/warm.jsonl.gz) · [Port release results](original/report.json)

The 7d2aa2ec donor changes `IdentityMap.lean` and `Native.lean` in the f4f5 compiler. Public staging reproduces both original production files. The held issuer uses the compiler-identical 918b011b source. Both compile the three original roots with the historical trusted-module export command. The public Core 635a→0ffd experiment has its own twelve-cell schedule. [Public Core receiver](../netpbm-endian-maps/README.md)

## Replay

Use Clang 18, Lean 4.19.0, the FFmpeg n8.1.1 Git source archive and the original 196,668-byte `lena.pnm` from the FFmpeg FATE sample root.

```sh
rsync rsync://fate-suite.ffmpeg.org/fate-suite/lena.pnm "$WORK/lena.pnm"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage netpbm-endian-donor --repo . --sources "$WORK/sources"
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build netpbm-endian-donor --sources "$WORK/sources" --cache "$WORK/products" --archive "$FFMPEG_ARCHIVE" --cc clang-18
python3 benchmarks/studies/ffmpeg/run.py port-netpbm-endian-donor --sources "$WORK/sources" --cache "$WORK/products" --input lena="$WORK/lena.pnm" --artifacts "$WORK/bounded" --cpu 32 --rounds 2 --warmups 0
python3 benchmarks/studies/ffmpeg/reservation_products/images/netpbm-endian-donor/schedule.py --sources "$WORK/sources" --cache "$WORK/products" --lena "$WORK/lena.pnm" --artifacts "$WORK/full" --cpu 32
```

The fresh full replay uses the original fixed work and admitted orders and records sibling activity on the ordinary worker. The historical cohort retains its reserved-sibling acceptance decisions. Vive source uses the project license. FFmpeg source and patch context use the upstream license, and its registered build uses the original version-3 setting. The FATE image is an external input.
