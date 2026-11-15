# Complete recode with the indexed Matroska writer

On Linux, the complete Vive command took a median 0.767, 0.950 and 0.969 times stock FFmpeg's wall time on the short, medium and large inputs sent to stdout. On named files the paired ratios were 0.754, 0.944 and 1.002.

The large-file result crosses parity. Switching only the writer within the Vive application produced much smaller differences. [All 450 process observations](results/rows.tsv) · [Paired summaries](results/summary.json)

| Input and sink | Stock FFmpeg, ms | Vive with C writer, ms | Vive with Vive writer, ms | Vive / stock, paired median [IQR] | Vive / C writer, paired median [IQR] |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short pipe | 4.321 | 3.442 | 3.364 | 0.767 [0.746, 0.786] | 0.976 [0.954, 0.993] |
| Short file | 4.849 | 3.718 | 3.623 | 0.754 [0.729, 0.776] | 0.979 [0.956, 1.042] |
| Medium pipe | 60.548 | 58.612 | 57.556 | 0.950 [0.852, 0.976] | 0.983 [0.948, 0.999] |
| Medium file | 64.511 | 61.610 | 61.620 | 0.944 [0.834, 0.978] | 0.991 [0.979, 1.006] |
| Large pipe | 159.184 | 156.949 | 155.578 | 0.969 [0.941, 0.994] | 0.990 [0.973, 1.008] |
| Large file | 162.442 | 168.119 | 164.811 | 1.002 [0.961, 1.043] | 0.980 [0.956, 0.997] |

Each arm median is over 24 process executions. Ratios divide elapsed time within each block, then take the median of those 24 ratios. Each of the six possible arm orders occurs four times per input and sink. Each arm ran one excluded warmup per input and sink. The clock surrounds launch and wait. File runs include output finalization and process exit, and pipe runs send the complete stream to the null device. Every process exited zero with empty stderr. [Runner](run.py) · [Reduction](summarize.py)

The Vive applications used the `e293808d` compiler, runtime headers, standard library and media source from `3049049`, Ubuntu Clang 18.1.3 and FFmpeg 8.1.1 at `239f2c73`. For the C-writer control we reused the indexed application's final link command, disabled its writer routing macro and removed only its native writer adapter and checked writer objects. Both Vive arms retain the same demuxer, workers, codec objects and linked libraries. Stock FFmpeg runs its own CLI and scheduler. The Vive profile emits its own encoder metadata and cluster layout. Stock also writes additional EBML metadata and CRCs. The ratios measure those runnable products. [Control link construction](control.py) · [Exact command templates and host](results/environment.json)

Before timing, all 18 input/transport/application outputs matched stock stream parameters, packets and payloads, display-order pictures, PCM and physical Segment Duration. Separate diagnostic runs matched the 258 retained pre-mux packet records. Seekable output adds Cues. Stock FFprobe independently reached all 28 checked keyframes in the index suite. The shared Intel Xeon Platinum 8573C host used logical CPUs 76 and 78, with SMT siblings 77 and 79 reserved idle by project convention. The cohort ran from 21:03:46 to 21:04:21 UTC on 2026-10-26. Other host activity continued. [Pre-timing media observations](results/admission.json) · [Physical index observations](../index-results.json)

The indexed executable was 21,310,896 bytes, including 14,893,386 bytes in ELF `.text`. The matched Vive executable with the C writer was 21,262,752 bytes with 14,852,186 bytes in `.text`. Enabling the checked writer added **48,144 file bytes and 41,200 bytes of machine code**. These applications both include FFmpeg’s writer for other commands. The full stock CLI has a different feature set. [Linked sizes](results/summary.json)
