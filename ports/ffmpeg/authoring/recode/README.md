# Hand-written serial C control for the MPEG-4 recode

Replacing the checked scheduler with C preserved the stock FFmpeg wall-time gap. On Apple M5 Max, the serial C command took **1.443× stock time** at 320×192 and **1.543×** at 640×360. Within the same blocks, the checked Vive command took 0.9% longer than C on the medium input and 1.4% less time on the large input. Stock finished first in every block for both sizes. [Raw process times](results/timing.tsv) · [Paired statistics and commands](results/timing.json)

| Input | Stock wall / child CPU (ms) | Vive wall / child CPU (ms) | C wall / child CPU (ms) | Paired C/stock | Paired Vive/stock | Paired Vive/C [95% interval] |
|---|---:|---:|---:|---:|---:|---:|
| 320×192, 96 pictures | 54.58 / 71.58 | 80.22 / 69.54 | 78.68 / 69.14 | 1.443 | 1.472 | 1.0087 [1.0003, 1.0511] |
| 640×360, 72 pictures | 127.35 / 187.78 | 194.45 / 184.71 | 197.03 / 186.87 | 1.543 | 1.527 | 0.9863 [0.9782, 0.9911] |

Each process opened the same already-compressed Matroska fixture, decoded and re-encoded it with one requested thread per codec, then wrote nonseekable Matroska to stdout redirected to the null device. The six possible arm orders each occurred four times per workload after two untimed warmups per arm. Absolute times are medians across 24 processes per cell. Ratios are medians of within-block wall-time ratios, with 10,000 bootstrap resamples stratified by arm order. Child CPU is user plus system time from `getrusage`. Stock consumed more child CPU than either serial command while finishing sooner. Separate thread samples recorded stock decoder and encoder work overlapping on the large input. [Fixture and command qualification](../../results/recode/bench-runs/a096baa/README.md) · [Worker observations](../../results/recode/diagnostics/README.md)

## What was compared

The C scheduler was written with the production protocol and oracle available. This is a diagnostic implementation of the same serial schedule. It calls the same `vr_*`, `vt_*` and `ve_*` leaves through `vive_recode_mpeg4`, retains the compressed packet and decoded frame on refusal, and finishes the encoder on a source error. The production Vive export uses its decoder and encoder module grants. The C source manages the corresponding lifetimes by hand. The study measures this one command and has no independent first-author or billed-token result. [C control](serial.c) · [Checked scheduler](../../recode/driver.vive)

The application was `a096baad8cf1b459545ac04a481d6772cadd0fe6` and the compiler was `07ba3363cd5da14675a82a273c0977d19c17fa09`. Each matched pair used the same hybrid FFmpeg libraries built at `0316e1041591dc4266f245edd2f4c2fdbb62d839`, with the image demuxer correction from `ebfb94e4ede324d0a9fa570ef467f38efadcd393`. Stock was FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`.

The production builder made 44 compiler calls per checked build. The C control retained all 42 other emitted C files, 42 other object files and `libvive_g711.a` byte-for-byte, then replayed the exact scheduler compilation and final link at their original working directories. Only `recode_mpeg4.o` changed among the link’s prebuilt inputs. Both ordinary checked binaries matched their separately built release counterparts byte-for-byte. The sanitizer objects embed their local compilation paths. All four matched pairs kept those paths identical within each pair. The archive includes the actual command vectors, NUL-delimited compiler logs and exact C source compiled. [Builder](build_control.py) · [Build and qualification receipt](results/qualification.json) · [Raw evidence](results/evidence.tar.gz)

## Qualification

The archived command oracle checked twelve stock cases and 90 pictures for each of the eight executables. It compared packet payloads, clocks and decoded pixels, including the bounded cases. The complete C and Vive reports were byte-identical. The zero-frame cap produced the same 610-byte header/trailer with zero frames. On the 29-picture input, the oracle observed 26 decoder send refusals, 22 encoder refusals while the decoder held a packet, and 11 exact decoder retries after an encoder refusal. It followed all three decoded pixel-plane backings across the handoff. The separate timing-fixture gate checked 177 pictures across the short, medium and large inputs before warmup. [Stock command oracle](../../recode/check.py) · [Timing-fixture oracle](../../results/recode/bench.py)

The archived native probe exercised 12 injected faults against both diagnostic scheduler objects, ordinarily and with ASan/UBSan. All four reports matched byte for byte. A failure on the eighth decoder read retained the seven committed pictures and matched the corresponding stock prefix. A refused second encoder write left one completed packet. All handles were released, error-result sentinels survived and no client sanitizer findings were recorded. The probe uses the linked production leaves and scheduler object in a small sentinel-checking client. [Fault cases and replay source](../../results/recode/native/README.md)

## Replay

Set `APP` to the extracted application archive, `NATIVE` to the selected `nativeC` binary, `MEDIA` to the directory containing the matched `stock` and `vive` FFmpeg builds, and `FIXTURES` to the official regenerated inputs. Run from the repository root. The official command and fixture runner was frozen at `8bae6552e6a2bed6153c00a86b298e18e5e005f2`. The outputs below use a new scratch directory.

```sh
set -e
CONTROL=ports/ffmpeg/authoring/recode
PAIR=$(mktemp -d)
for arm in public diagnostic public-sanitized diagnostic-sanitized; do
    set --
    case "$arm" in diagnostic*) set -- "$@" --diagnostic ;; esac
    case "$arm" in *sanitized) set -- "$@" --sanitize ;; esac
    python3 "$CONTROL/build_control.py" --source-root "$APP" --native-c "$NATIVE" \
        --ffmpeg-build "$MEDIA/vive" --work "$PAIR/$arm" "$@"
done
for v in c vive; do
    mkdir -p "$PAIR/qualification/$v/media"
    ASAN_OPTIONS="halt_on_error=1:log_path=$PAIR/qualification/$v/asan" \
    UBSAN_OPTIONS="halt_on_error=1:log_path=$PAIR/qualification/$v/ubsan" \
    python3 "$APP/ports/ffmpeg/recode/check.py" --stock-build "$MEDIA/stock" \
        --public "$PAIR/public/$v/vive-ffmpeg" --diagnostic "$PAIR/diagnostic/$v/vive-ffmpeg" \
        --public-sanitized "$PAIR/public-sanitized/$v/vive-ffmpeg" \
        --diagnostic-sanitized "$PAIR/diagnostic-sanitized/$v/vive-ffmpeg" \
        --source-revision a096baad8cf1b459545ac04a481d6772cadd0fe6 \
        --work "$PAIR/qualification/$v/media" --report "$PAIR/qualification/$v/oracle.json"
done
cmp "$PAIR/qualification/c/oracle.json" "$PAIR/qualification/vive/oracle.json"
python3 "$CONTROL/bench_control.py" --stock "$MEDIA/stock/ffmpeg" --pairs "$PAIR" \
    --fixtures "$FIXTURES" --qualification "$PAIR/benchmark-media"
python3 "$CONTROL/bench_control.py" --stock "$MEDIA/stock/ffmpeg" --pairs "$PAIR" \
    --fixtures "$FIXTURES" --qualification "$PAIR/benchmark-media" --measure "$PAIR/timing.json"
```
