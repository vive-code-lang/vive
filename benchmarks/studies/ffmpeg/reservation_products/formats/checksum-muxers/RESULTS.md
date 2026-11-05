# FFmpeg checksum muxer results

The six checked muxers retained their original complete output in both frozen Vive revisions. Across the two 432-group pre/post runs, none of the 18 workloads in either FFmpeg distribution changed its paired median by 5%. The resident client timed the actual header, 906 AVPackets and trailer. File and kernel-pipe measurements timed complete FFmpeg processes and used their separate original output wires. [Measurement code](run.py) · [Paired observations and all completed child records](qualification.json.gz)

| Resident muxer | Original release checked/stock | Fresh release checked/stock | Fresh Git local/off |
|---|---:|---:|---:|
| hash | 0.973 | 0.994 | 0.977 |
| md5 | 1.000 | 1.004 | 1.004 |
| streamhash | 0.970 | 0.987 | 0.981 |
| framehash | 0.739 | 0.739 | 0.741 |
| framemd5 | 0.757 | 0.759 | 0.757 |
| framecrc | 0.692 | 0.687 | 0.669 |

The historical clock at `12f58fad` accepted 432 of 522 groups and observed 6,228 child processes. A fresh execution of the same four archived programs and original controller on Xeon 8573C accepted 432 of 565 groups and checked 6,016 children. Fresh source builds then checked 5,360 historical-arm children and 11,132 frozen-pair children. Each complete cohort used all 24 four-arm orders per workload, 16 packet passes per resident arm and four FFmpeg processes per file or pipe arm. The 36 post/pre medians ranged from 0.985–1.022× and 0.984–1.020× at the two seeds. [Original measurement](original-results.json.gz) · [Fresh cohorts](qualification.json.gz)

The public source recipe restored the 17 original provider and adapter inputs. The public historical issuer produced all six original C units and the embedded host header byte for byte. In each official-release checked build, the three muxer objects imported all six Vive exports. The corresponding Git builds had zero undefined Vive exports in those objects because the provider was compiled into the muxer. Both origins used the original 932,864-byte FATE sample. The worker read the retained copy and checked all 18 complete wires. [Source recipe](study.json) · [FFmpeg FATE sample index](https://fate-suite.ffmpeg.org/tscc/)

The packet-prefix microbenchmarks isolate the five signed metadata fields before FFmpeg appends its digest. Both stock Vive revisions beat Clang C++ and Rust on ordinary video and audio packet fields in the two original native seeds. The signed-extrema controls identify separate costs in decimal-width calculation and digit emission. [Packet-prefix observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/checksum-prefix/native.json.gz) · [Signed-field controls](diagnostics/RESULTS.md)
