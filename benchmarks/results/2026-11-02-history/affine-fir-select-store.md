# Integer FIR, FFV1 and Core export performance

Both frozen Vive compilers remain slower than the independent C++ and Rust integer FIR implementations on all 40 Xeon cases. The gap survives inside FFmpeg's registered resampler. The frozen compilers execute the same marked instructions on every FIR case, and their timing difference misses the repeated 5% screen. The selected FFV1 applications also show no repeatable pre/post slowdown. The compiler itself uses 17–42% more instructions to export seven real procedures after unification.

These measurements supplement the frozen 445-case native matrix. They use the real registered FFmpeg 8.1.1 API, its integer FIR callback, the selected FFV1 codec clients and the one-shot Core compiler. [Run the studies](../../studies/core/scoped_history/audio/products/README.md)

## Integer FIR

| Post-unification CPU / baseline CPU | Cases | Median range across both seeds |
|---|---:|---:|
| Full FFmpeg stream / Clang++ worker | 8 | 3.92–6.93× |
| Full FFmpeg stream / Rust worker | 8 | 3.49–5.93× |
| Full FFmpeg stream / stock FFmpeg | 8 | 4.42–42.23× |
| Direct FIR callback / Clang++ worker | 32 | 1.79–6.81× |
| Direct FIR callback / Rust worker | 32 | 1.65–5.82× |

Each of the 80 C++/Rust case comparisons clears a median ratio of 1.05 in both 12-block seeds, with both paired 95% lower bounds above 1. The eight stock FFmpeg comparisons provide a separate application control. The experiment uses one Intel Xeon Platinum 8573C timing CPU with its sibling parked, Clang 18.1.3 and Rust 1.88.0. The complete per-case medians, intervals, event counts and shuffled arm order are retained. [Paired samples](evidence/ffmpeg/scoped-audio-cohorts.json.gz) · [Case comparisons](evidence/ffmpeg/scoped-audio-screen.json.gz)

The full API converts 48,000 stereo frames at 48 kHz to 44,100 frames at 44.1 kHz. Each arm produces the original PCM byte for byte. Separate instrumentation of the historical affine and both frozen providers records 554 FIR callbacks and 88,200 samples per stream. The 2,048-frame receiver preserves 26 callbacks, produces 1,882 complete stereo frames and checks the flushed boundary against stock FFmpeg. All 56 retained original ELF executions and 72 full-stream executions linked against a freshly built minimal SDK passed the same PCM checks. [Output and callback observations](evidence/ffmpeg/scoped-audio-controls.json.gz)

For 32-bit samples, 64 taps and interpolation, the first seed measured 54.82 ms before unification, 53.76 ms after, 8.12 ms for Clang++, 9.65 ms for Rust and 7.26 ms for stock FFmpeg. The historical pre-affine and affine compilers took 27.59 and 10.48 ms on the same stream. Across all eight streams the adjacent affine compiler reduces marked instructions to 29.6–50.9% of its predecessor. That measured historical improvement gives a second checked implementation for diagnosing the present gap. [Original compiler and workload pins](../../studies/core/scoped_history/audio/products/sources.json)

The checked dot product tests sample width and byte order inside the tap loop. The C++ and Rust controls select their specialized workers outside the loop. Moving width selection outside the checked Vive loop reduces marked instructions by 22.0–42.1% and CPU time by 32.3–52.8% on the 16 stored callback inputs. Moving byte-order selection alone gives a similar result. Specializing both gives essentially the same counts as width alone. Every dynamic control exactly matches the original post-unification O3 callback count. The width-specialized callback still executes 2.41–4.27× Clang++ and 2.07–3.13× Rust instructions. This isolates the cost of invariant dispatch and leaves a measurable residual for the checked byte-window lowering. [Checked specialization](../../studies/core/scoped_history/audio/products/fir_modes.py) · [Marked instructions](evidence/ffmpeg/scoped-audio-controls.json.gz) · [Integer FIR issue #202](https://github.com/vive-code-lang/vive/issues/202)

## Selected FFV1 work

The selected compiler experiment has 12 timed gray cells. They encode and decode seven frames at 65×37, 128×64 and 257×19 under GCC 13.3 O2 and O3. Another six cells encode and decode the original Rice, range and custom10 FFV1 v3 streams at GCC O2. Each v3 clock covers three six-frame sequences and reports 216 checked plane calls. All frozen and historical arms reproduce the original packets and decoded planes. No whole-process or v3 plane-clock comparison passes the repeated slowdown screen for selected/predecessor or post/pre. The original selected trial also checked 39 WebP outputs and 15 gray outputs. [Codec clocks and plane observations](evidence/ffmpeg/scoped-audio-cohorts.json.gz)

The historical regrade recalculates 676 paired intervals from 3,040 raw blocks across the original FIR, gray, v3 and broader select/store trials. The broader trial’s 24 timed gray/WebP cells belong to an unselected compiler candidate. The archived three compiler censuses each contain 1,281 export attempts, with 954 admitted and 327 refused on both arms. Their identical products or refusals number 1,279 for affine, 1,269 for selected select/store and 1,261 for the broader candidate. The registry census and its seven live compiler exports answer different questions. [Original samples and census](../../studies/core/scoped_history/audio/products/historical/events.json.gz)

## Compiler cost

The fresh receiver records 70 whole-process exports across the three historical compilers and both frozen compilers. Every historical emitted C byte count matches its original record. Rebuilding the three original compilers from the public Git base and source patches also reproduces all 93 saved C products byte for byte, including 68 FFV1 units, four FIR units and 21 application exports. The seven frozen post/pre instruction ratios are 1.17 for CID text, 1.33 for AllYUV, 1.39 for the image-lanes scaler, 1.22 for block SHA-256, 1.26 for UUIDv5, 1.41 for REST mutation reply and 1.42 for the byte-row scaler. Emitted C changes by −658 to +3 bytes. [Compiler measurements and exclusive profiles](evidence/ffmpeg/scoped-audio-exports.json.gz)

An empty compiler invocation costs 6,258,351 instructions before and 6,408,646 after. A successful one-word checked export costs 6,513,988 and 6,767,502. The real exports add 2.11–86.63 million instructions. On REST mutation reply, matching function families across the renamed compiler namespaces attributes 12.54 million extra instructions to Lean reference counting, 12.10 million to allocation and 0.29 million to WordCircuit. The profile retains the other measured work for phase-level investigation. [Reachable lowering issue](https://github.com/vive-code-lang/vive/issues/88) · [Checking and export issue](https://github.com/vive-code-lang/vive/issues/89)
