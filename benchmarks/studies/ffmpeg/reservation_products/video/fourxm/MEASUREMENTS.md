# Registered 4XM decoder measurements

The final checked decoder used 1.767× and 1.752× stock FFmpeg thread CPU per frame on the 174-packet version-2 film. The earlier P-stream decoder used 1.133× and 1.134×. Both executed the same 109,031 checked predictor calls and spent exactly 30,761,704 guest instructions in them. The final source also ran 109,031 checked P commands and 152,130 each of the checked split and VLC routines. Those three routines accounted for 40,638,082 self instructions. The complete marked AVCodec work increased from 52,198,433 to 97,138,351 instructions. [Complete film clocks](../results/fourxm-source-clock.json.gz) · [Guest instructions and calls](../results/fourxm-predictive-instructions.json.gz)

The clean public-source build reproduced 125 inputs across eight decoder roles. The companion copy build reproduced 59 inputs across four roles. All 146 compiled objects matched the timed build in every executable section. All 59 linked programs kept the same executable section layout and every named function address and size. Full disassembly of three representative resident programs found only changed RIP-relative offsets to read-only data. All 112 cold-link confirmation groups passed sibling admission. The relinked final version-2 decoder used 1.751×/1.743× stock CPU, with 1.182×/1.183× on the version-1 colour I-picture and 1.207×/1.192× on the Dracula colour I-picture. [Source and linked-code qualification](../results/fourxm-public-source.json.gz) · [Cold-link clocks](../results/fourxm-cold-clocks.json.gz)

## Complete films

Each cell below gives the median within-block thread CPU ratio to the stock C decoder for seeds 17 and 73. The ten-product cohort admitted 80 of 82 groups on CPU 92 of an Intel Xeon Platinum 8573C, with zero observed busy jiffies on sibling 93. Its 800 accepted children accumulated 12.645 seconds inside the registered AVCodec interval. Packet loading and complete output checks occur outside that interval. [Source-stage samples](../results/fourxm-source-clock.json.gz)

| Input | R41 intra / stock | R42 word copy / stock | P-stream / stock | Final / stock |
| --- | --- | --- | --- | --- |
| Version 1, 15 pictures | 1.091 / 1.071 | 1.052 / 1.040 | 1.045 / 1.040 | 1.613 / 1.583 |
| Version 2, 174 pictures | 1.354 / 1.350 | 1.127 / 1.122 | 1.133 / 1.134 | 1.767 / 1.752 |
| Dracula, 26 pictures | 1.101 / 1.095 | 1.062 / 1.060 | 1.058 / 1.060 | 1.740 / 1.733 |
| Five isolated IFR2 packets | 1.071 / 1.077 | 1.052 / 1.036 | 1.042 / 1.042 | 1.041 / 1.041 |

The separate R41 replay compares stock, predictive, guarded and intra programs from both restored SDK origins. The resident receiver clocks each send/receive pair. The whole-file and real stdin receivers clock the child through its complete rawvideo transfer and retain wait4 user and system CPU. The restored actors admitted all 160 balanced groups, with 640 timed children and 12.757 seconds inside those intervals. The source rebuild admitted all 80 groups, with 320 children and 6.424 seconds. The original R41 field at `75fe3dec` used 80 admitted groups, 20 excluded attempts and 1,044 timed children. [R41 samples](../results/fourxm-r41-clock.json.gz)

## One warmed I-picture

The original caller decodes the first I packet once, holds that frame, and submits the same packet again. It marks only the second AVCodec send/receive. The native clock uses the same two source markers. Each child must preserve both frames and the compressed packet after decoder and format teardown. The 500 accepted children in 100 of 101 groups spent 0.684 seconds inside those calls. [Original marked caller](classic.c) · [Native clock adapter](picture_clock.c) · [Native samples](../results/fourxm-classic-clock.json.gz)

| Input | Final / stock | Final / earlier checked row |
| --- | --- | --- |
| Version 1, colour | 1.187 / 1.164 | 1.078 / 1.084 |
| Version 1, gray | 1.168 / 1.167 | 1.059 / 1.068 |
| Dracula, colour | 1.221 / 1.215 | 1.132 / 1.132 |
| Dracula, gray | 1.185 / 1.178 | 1.097 / 1.090 |
| Version 2, IFR2 colour | 0.982 / 0.991 | 0.986 / 0.998 |

On the 640×480 version-1 colour picture, stock executed 15,843,061 guest instructions, the initial checked RGB conversion 21,222,345, and the selected row conversion 18,335,145. The later two-pass checked IDCT plus that row used 21,785,551 with either public issuer. The row-only and final arms both spent 7,983,600 inclusive instructions in 1,200 RGB callbacks. Stock and row-only spent 4,255,200 in 7,200 native block IDCT calls. The final arm spent 7,715,216 in 1,200 checked macroblock IDCT calls. The gray control invokes four native block transforms per macroblock, and the IFR2 control invokes neither classic callback. [Fresh marked profiles](../results/fourxm-classic-instructions.json.gz)

The public field reader recounts all 285 original marked Callgrind dumps from the RGB, row and two-pass IDCT studies. An arm64 macOS run reproduced every counter and function entry from the independently restored Linux raw-field directories. The compact fixture retains the original counter records and names. [Original dumps](original-classic-counts.jsonl.gz) · [Field qualification](../results/fourxm-classic-original-fields.json.gz)

## Running the receivers

Use the base product build and named films in the [decoder guide](README.md). The historical source roles, fixed-width copy interventions and complete block histogram have a [separate product guide](../fourxm-copy/README.md).

```sh
./benchmarks/bench study ffmpeg-fourxm-r41-clock --cache "$CACHE" --film version1 --cpu "$CPU" --rounds 4 --seed 17 --artifacts "$OUT/r41"
./benchmarks/bench study ffmpeg-fourxm-source-clock --cache "$CACHE" --input version2="$V2" --film version2 --cpu "$CPU" --rounds 10 --seed 17 --seed 73 --artifacts "$OUT/sources"
./benchmarks/bench study ffmpeg-fourxm-predictive-instructions --cache "$CACHE" --input version2="$V2" --film version2 --cpu "$CPU" --artifacts "$OUT/predictive"
./benchmarks/bench study ffmpeg-fourxm-classic-instructions --cache "$CACHE" --film version1 --cpu "$CPU" --artifacts "$OUT/classic-guest"
./benchmarks/bench study ffmpeg-fourxm-classic-clock --cache "$CACHE" --film version1 --cpu "$CPU" --rounds 10 --seed 17 --seed 73 --artifacts "$OUT/classic-cpu"
./benchmarks/bench study ffmpeg-fourxm-classic-original-fields --artifacts "$OUT/original-fields"
```

The original field roots are `work/2026-10-28/bmp-codec-f89-ffmpeg-bmp-codec-f89/payloads/{fourxm-8afd292d-original-clock-participants,fourxm-8afd292d-fixed-clock,fourxm-classic-rgb-92798613-source,fourxm-classic-row-410f708a-source,fourxm-classic-idct-a2eade61-source}`. The saved reports separate restored original programs, original counter fields, source-built guest profiles and source-built native clocks.

The two measured follow-ups isolate recursive command dispatch in version-2 predictive decoding and the checked two-pass transform on warmed classic I-pictures. [Predictive tree #242](https://github.com/vive-code-lang/vive/issues/242) · [Classic IDCT #243](https://github.com/vive-code-lang/vive/issues/243)
