# Two-worker MPEG-4 recoding on Linux

With two physical cores available, the two-worker Vive recoder took **38.2% less elapsed time** than serial Vive on the 320×192 input and **38.3% less** at 640×360. It finished sooner in all 24 paired rounds at both sizes. Relative to stock FFmpeg, its paired median elapsed time was **0.982×** and **1.005×**, respectively. Both middle intervals include parity. On the nine-picture clip the parallel command took a paired **0.27 ms longer than serial Vive** and **0.97 ms less than stock**.

| Input | Pictures | Wall ms, stock / serial / parallel | Parallel / serial wall [P25, P75] | Parallel / stock wall [P25, P75] |
| --- | ---: | ---: | ---: | ---: |
| 48×32 | 9 | 5.882 / 4.639 / 4.942 | 1.065 [1.039, 1.104] | 0.829 [0.798, 0.869] |
| 320×192 | 96 | 60.073 / 93.705 / 57.629 | 0.618 [0.604, 0.652] | 0.982 [0.924, 1.018] |
| 640×360 | 72 | 149.417 / 245.639 / 149.755 | 0.617 [0.603, 0.637] | 1.005 [0.957, 1.053] |

Times are medians of 24 fresh processes per cell. Each ratio uses matching observations from the same block and input. Brackets describe the middle half of the 24 paired ratios using inclusive quartiles. The original Linux analysis computed no bootstrap confidence limits. An independent review reproduced the order, medians and quartiles from the saved observations. [216 raw process timings](rows.tsv) · [All distributions and paired differences](summary.json)

| Input | Child CPU ms, stock / serial / parallel | Parallel / serial CPU [P25, P75] | Parallel / stock CPU [P25, P75] |
| --- | ---: | ---: | ---: |
| 48×32 | 6.157 / 4.459 / 4.947 | 1.099 [1.071, 1.148] | 0.790 [0.768, 0.819] |
| 320×192 | 100.057 / 93.304 / 94.554 | 1.016 [0.989, 1.077] | 0.959 [0.930, 1.003] |
| 640×360 | 252.334 / 245.276 / 247.041 | 1.018 [0.994, 1.058] | 0.976 [0.943, 1.009] |

Child CPU is user plus system time across the process’s threads. The medium and large parallel processes used 1.64 and 1.65 CPU seconds per elapsed second, versus 1.00 for serial Vive. Each command requested one decoder thread and one encoder thread. These are complete command measurements, including codec work, file I/O and process startup. [Earlier one/two-core serial comparison](../../../diagnostics/linux/README.md)

## Media qualification and capture order

1. Before timing, the production parallel build, its diagnostic and sanitizer variants, and the archived serial command each passed the separate 12-case Linux application gate. Their 90 pictures, 10,099 MPEG-4 packet bytes, timestamps and 829,440 decoded bytes matched the same-host stock controls. The diagnostic programs also passed ten queue/fault cases and four output-sentinel checks. The library correspondence review below preceded the timed run. [Pre-timing application gate](../oracle.md) · [Linux oracle result](../oracle-linux-x86_64.json)
2. The benchmark then warmed each executable once on each of the three inputs and ran 216 processes. Each command opened the same Matroska input, requested one thread for each MPEG-4 codec and wrote nonseekable Matroska stdout to the null device. It used two B frames, a 12-frame GOP and quantizer 3. Every case used all six arm orders four times. The runner shuffled the sequence of cases each block, using seed 20261031. It recorded elapsed time around `taskset` process launch and completion, and child user and system time using `getrusage`. It recorded per-process durations only. Absolute UTC start and finish were not captured. [Exact argv with path placeholders](commands.json) · [Metadata](metadata.json)
3. **After timing and CPU release**, nine fresh unpinned commands captured Matroska output for the three exact inputs across stock, serial and parallel. The full per-file observations agreed on stream profile, packet boundaries and clocks, codec extradata, compressed packet bytes and decoded YUV for all 177 pictures. The successful one-off used the shared `command` and `examine` helpers. An import-name collision in its first invocation ended before any comparison. The retained receipt records the successful nine captures. [Fixture manifest](fixtures.json) · [Post-timing comparison result](admission.json) · [Portable replay of that separate check](verify_fixtures.py)

## Host, source and library correspondence

The shared host ran Linux 6.2.0-1019-azure x86-64 on an Intel Xeon Platinum 8573C, with glibc 2.39, Python 3.12.13 and Ubuntu Clang 18.1.3. All timed children were pinned to logical CPUs 72 and 74, physical cores 36 and 37 on socket 0, NUMA node 1. The team reserved their SMT siblings 73 and 75. Other unpinned processes could still run on those CPUs. [Full CPU topology](../../../diagnostics/linux/metadata.json)

The parallel executable came from `c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3`. The archived serial executable came from `a096baad8cf1b459545ac04a481d6772cadd0fe6`. Both applications were compiled with Core `07ba3363cd5da14675a82a273c0977d19c17fa09`. Stock FFmpeg and the linked libraries used FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`.

The **original Linux hybrid** was built from Vive `3a706b671ac88f1f662216808af63671bb4c86a1`, with twelve callback archives generated by compiler `4f0088599786dac617866c53603416c915ac46da`, then patched for the image demuxer’s post-open failures. The source-mapping audit compared it with the requested `0316e1041591dc4266f245edd2f4c2fdbb62d839` and `ebfb94e4ede324d0a9fa570ef467f38efadcd393` implementation. All 35 modules/patches and 40 supporting inputs matched. A compiler matched to 197 inputs from `0316e104` regenerated all 32 linked callback C units byte for byte. Applying the exact image2 patch reproduced the repaired source. Across 2,314 members in seven original and repaired FFmpeg archives, only `libavformat.a:img2dec.o` changed. All four compared configuration headers matched. This identifies the implementation and preserves its original build provenance. Linux used its own stock-generated fixtures and native artifacts. [Detailed correspondence](library-comparison.json) · [Original Linux hybrid build](../../../../encode/scheduler/linux/hybrid-build.json) · [Linux image2 repair](../../../../io/image2/linux-relink.json)

## Replay

Compile or supply the stock, archived serial and opt-in parallel Linux executables above. Run the [pre-timing functional gate](../oracle.md) with the corresponding diagnostic and sanitizer binaries. Set `STOCK`, `SERIAL` and `PARALLEL` to the ordinary executable files and `SCRATCH` to a new work directory. Use logical CPU IDs backed by two separate physical cores in your allowed cpuset. The recorded mask was `72,74`.

```sh
REC=ports/ffmpeg/results/recode
LINUX="$REC/parallel/c2be66d/linux"
mkdir -p "$SCRATCH"
python3 "$REC/bench.py" --stock "$STOCK" --fixtures "$SCRATCH/fixtures" --prepare
python3 "$LINUX/run.py" --stock "$STOCK" --serial "$SERIAL" --parallel "$PARALLEL" \
  --fixtures "$SCRATCH/fixtures" --cpus 72,74 --output "$SCRATCH/timing"
python3 "$LINUX/verify_fixtures.py" --stock "$STOCK" --serial "$SERIAL" --parallel "$PARALLEL" \
  --fixtures "$SCRATCH/fixtures" --out "$SCRATCH/captures"
python3 "$LINUX/summary.py" "$SCRATCH/timing/rows.tsv"
```

The published `rows.tsv`, `fixtures.json` and `admission.json` are byte-identical to the run owner’s files. `commands.json` changes only machine-local binary and fixture path prefixes. The timing script adds an optional CPU mask to the archived runner and defaults to the original mask. The separately authored fixture replay runs the same successful one-off checks without applying that mask. [Runner](run.py) · [Offline reconciliation](summary.py)
