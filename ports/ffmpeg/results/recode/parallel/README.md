# Overlapping MPEG-4 decoding and encoding

The opt-in Vive command at `c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3` runs the checked decoder on a worker and the checked encoder on the calling thread. On the M5, this cut elapsed time by 32% and 33% on the two larger inputs. Against stock FFmpeg the paired ratios were 1.027 and 1.030. All 177 pictures in the timing corpus matched on compressed packet bytes, decoded pixels and timestamps. [Build and profile](../../../recode/) · [Timing observations](c2be66d/bench.tsv) · [Media qualification](c2be66d/qualification.json)

| M5 input | Stock median | Serial Vive median | Two-worker Vive median | Two-worker / stock, paired 95% interval |
|---|---:|---:|---:|---:|
| 48×32, 9 pictures | 13.28 ms | 13.22 ms | 13.37 ms | 1.001 [0.973, 1.017] |
| 320×192, 96 pictures | 53.73 ms | 80.97 ms | 54.88 ms | 1.027 [0.999, 1.054] |
| 640×360, 72 pictures | 126.84 ms | 195.56 ms | 131.31 ms | 1.030 [1.002, 1.045] |

Each arm runs the full Matroska command with one thread per codec. All 216 timed processes are retained, with four repetitions of each of the six possible orders per input. The earlier serial-only study measured stock’s named decoder and encoder accumulating approximately 1.7 CPU seconds per elapsed second together. The new command recovers most of that overlap on the same host. [Paired timing statistics](c2be66d/bench.json) · [Earlier CPU and affinity studies](../diagnostics/) · [Earlier serial C control](../../../authoring/recode/)

The Linux run pinned the three programs to the same two physical Xeon cores. On both longer clips the two-worker command took about 62% of serial time. On the nine-picture clip the additional worker cost 6.5% relative to serial. Linux qualified the twelve-case corpus before timing and compared the exact three timing fixtures after collection. Both hosts preserved all observations. [Linux methods, fixture comparison and ordered rows](c2be66d/linux/)

| Linux input | Stock median | Serial Vive median | Two-worker Vive median | Two-worker / stock, paired median [P25, P75] |
|---|---:|---:|---:|---:|
| 48×32, 9 pictures | 5.88 ms | 4.64 ms | 4.94 ms | 0.829 [0.798, 0.869] |
| 320×192, 96 pictures | 60.07 ms | 93.71 ms | 57.63 ms | 0.982 [0.924, 1.018] |
| 640×360, 72 pictures | 149.42 ms | 245.64 ms | 149.76 ms | 1.005 [0.957, 1.053] |

## What crosses the thread boundary

On a successful offer, the producer transfers its entire decoded `AVFrame` to a capacity-one queue and takes the queue’s empty shell. On a refused offer it still owns the original frame. The encoder takes that descriptor and keeps it through any codec retry. Each arm on macOS and Linux matched twelve same-host stock cases. The diagnostic runs traced the original frame and all three plane pointers and backing buffers across the transfer. Source admission, the mutable codec contexts and the writer each have a single owner. [Checked decoder and encoder](../../../recode/parallel.vive) · [Queue and thread lifetime](../../../recode/parallel.c) · [Acceptance on both hosts](c2be66d/oracle.md)

The live pipe test sent only an initial prefix of a compressed video and left its writer open. A four-picture cap exited normally. Closing the stdout reader forced a real `EPIPE`. Cancellation woke the decoder from an empty stdin pipe, and both workers exited with an error. Separate fixtures exercised cancellation with three outstanding pictures, aliasing during output creation and the shutdown path after an injected `pthread_join` error. [Media and live-pipe replay](../../../recode/parallel_check.py) · [Native job checks](native/) · [ASan/UBSan and TSan transfer audit](transfer-audit/)

The worker change adds 3,423 `o200k_base` tokens of checked source, 4,159 of native host code and 138 of build wiring over `a096baa`. The C portion supplies pthread lifetime, native frame and I/O operations. The successful and refused ownership transitions and the codec loops are authored in Vive. These are source counts. The next reusable language facility needs to express which owners may cross threads, which must stay on their original thread and who must join a cancelled worker. [Source cost and replay](authoring.md) · [Generic mailbox and checked transfer experiment](../../../recode/experiments/transfer/)

The compiler shipped with the port, the integrated compiler and the subsequent span-optimization compiler each emitted the same 44 C files per profile as the timed compiler. Each passed the four-profile media corpus again. [Compiler revisions and replay](compiler/)
