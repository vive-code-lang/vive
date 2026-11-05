# Typed loop bodies, bulk copies and container performance

Fused Sobel takes **42–43% of its previous time on M5 Max and 16–17% on Xeon 8573C**. Planar conversion takes 47% and 35%, respectively, and beats both handwritten controls on both CPUs. The changes also cut owned UTF‑8 execution time by 31–36% and reserved collision-chain time by 54–57%. Wrapped deque time falls by 42–45% on M5. Xeon already outlined the same relocation worker. [Release source](https://github.com/vive-code-lang/vive/commit/3b245f84b1bd8ace90d0806b4d0bd5d6319c90de) · [Measured candidate](https://github.com/vive-code-lang/vive/commit/e4c1f3dd8ab932bb077f5b9e8b613fef5c342756)

## Native execution

The suite compared 44 cases across 32 kernels using the same inputs, driver, Clang C++ and Rust controls on each host. Each Vive arm used its own compiler, runtime and production standard library. The first 39 cases come from the prior release comparison. Four opt-in deque phases and one growing collision chain complete this run. Each seed ran 16 balanced, interleaved blocks with a 2 ms target sample. Xeon ran on logical CPU 6. M5 used the macOS scheduler. [Previous comparison](../2026-11-03-unified-loops/README.md) · [Toolchains and CPU placement](qualification.json)

Absolute times below are medians from seed 20261102. Each ratio is the median of paired observations. A range spans the two seed medians. Smaller ratios mean faster Vive execution. The TSV also gives per-call and per-unit times and paired 95% intervals for every case. [Native results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/native.tsv)

| Native workload | M5 Max release → candidate | M5 candidate / C++ and Rust | Xeon 8573C release → candidate | Xeon candidate / C++ and Rust |
| --- | --- | --- | --- | --- |
| Fused Sobel, ns/pixel | 1.76 → 0.75 | 1.38× / 1.42–1.43× | 4.58 → 0.78 | 1.01–1.02× / 0.32–0.33× |
| Planar YUV420 to RGB0, ns/pixel | 2.04 → 0.97 | 0.53× / 0.82× | 3.93 → 1.36 | 0.42–0.43× / 0.72× |
| Owned UTF‑8, ns/input byte | 0.79 → 0.51 | 0.85–0.87× / 1.23–1.28× | 1.47 → 1.01 | 1.40–1.42× / 1.10–1.17× |
| Reserved collision chain, µs/history | 84.5 → 36.5 | 0.44–0.45× / 0.67× | 131.2 → 57.5 | 0.96–0.98× / 0.54× |
| Growing collision chain, µs/history | 81.0 → 39.4 | 0.49× / 0.63–0.64× | 123.6 → 56.9 | 0.89–0.90× / 0.49–0.50× |
| Reserved dispersed hash, µs/history | 6.2 → 6.2 | 0.55× / 1.26× | 12.7 → 13.0 | 0.47–0.49× / 1.18–1.21× |
| Wrapped deque, ns/lifecycle | 850 → 492 | 0.99–1.02× / 1.32–1.33× | 790 → 806 | 1.08–1.11× / 1.44–1.45× |

Across all 44 cases, neither host had a runtime increase above 5% with both seed medians above that threshold and both paired intervals above parity. The largest remaining whole workloads slower than both controls on M5 are the Surface AV1 header (1.81–1.85×), WavPack sign reads (1.54–1.56×) and fused Sobel (1.38–1.43×). On Xeon, first-byte refusal costs 1.48–1.53× the controls and late DocID comparison costs 1.30–1.39×. These are timings of the named microbenchmarks. [All paired comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/native.tsv)

## What executed

- **Sobel.** The C plan selects a fitted floating-point map at Core header 6. After checking span fit, physical separation and the floating-point environment, the worker processes 16 pixels per group. The M5 object contains packed FMA and square root. Xeon emits packed FMA and `vsqrtps`. In a separate coverage build, each host executed 714 complete groups with zero replays on the stock row. Exceptional groups restore floating-point status and replay from the source header. Finite-result propagation and a narrow prefix comparison reduced M5 time from about 0.99 to 0.77 ns/pixel in a matched development comparison. [Decisions](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/decisions.json.gz) · [Object instructions and coverage](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/emission.json.gz) · [Development treatments](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/attribution.json.gz)
- **Planar conversion.** Header 16 selects a fitted strided map. Six coefficients flow through pure checked helpers. Their ranges let the pixel arithmetic use signed 32-bit lanes. The forward map executed 576 pixel iterations over 36 loop entries in the coverage probe. In the four-way comparison, substituting constant coefficients alone gave about 1.63 ns/pixel on M5. Narrow arithmetic gave about 0.99. Xeon went from about 1.82 to 1.33 ns/pixel. The final workers contain packed integer multiply and shifts on both targets. [Coefficient and width comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/attribution.json.gz) · [Executed code](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/emission.json.gz)
- **Owned UTF‑8.** The constructor preflights the fresh buffer and appends the fitted prefix in bulk. The writer advances source and destination together over complete words and the remaining bytes. The stock coverage probe reached 19 bulk constructor copies and 18 bulk writer copies per host. The mixed input reached zero 16-byte ASCII groups. [Selected constructor plan](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/decisions.json.gz) · [Executed bulk copies](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/emission.json.gz)
- **Hash chains.** Collision-heavy insertion visits each occupied chain once. In the reserved 256-key history, measured comparisons during fill fell from 65,536 to 32,896. Lookup and removal took 512 comparisons under either ordering. With lazy growth, fill fell from 65,452 to 32,896 while lookup and removal rose from 680 to 4,316. Timing the entire growing history captures both effects. Dispersed input stayed within 1.2% of its old median in both seeds on both hosts. [Visit counts and histories](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/attribution.json.gz) · [Lifecycle times](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/native.tsv)

### Deque phases

Each row runs the full 256-word head-quarter history and times one interval. The controls perform equivalent queue operations with a segmented C++ deque and a Rust ring. The single full push includes ring relocation for Vive and Rust. Independent phase samples include clock overhead, so use the uninstrumented lifecycle above for the total. [Phase definitions](../../cases/stdlib/queues/std_queue_wrap_phases/README.md) · [Both seeds](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/native.tsv)

| Timed deque phase, ns/lifecycle | M5 release → candidate | M5 C++ / Rust | Xeon release → candidate | Xeon C++ / Rust |
| --- | --- | --- | --- | --- |
| Allocate and fill 256 | 448 → 168 | 157 / 92 | 356 → 337 | 297 / 187 |
| 64 pop/push pairs | 144 → 64 | 50 / 33 | 133 → 133 | 138 / 62 |
| Push one word into the full ring | 64 → 66 | 13 / 42 | 46 → 45 | 20 / 37 |
| Drain 257, digest and release | 196 → 197 | 312 / 225 | 320 → 321 | 314 / 295 |

The M5 worker now inlines the common push and outlines relocation. The whole and marked M5 speed objects match the isolated relocation-only treatment. The whole and marked Xeon instructions and relocations match the release. On M5, the largest remaining excess over Rust is the 256 insertions, costing another 75–86 ns per lifecycle. Fill also accounts for the largest measured difference on Xeon. [Outlining comparison](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/attribution.json.gz) · [Object comparisons](qualification.json)

## Compiler time

The shared optimizer clock begins after admission and specialization. The C worker clock renders prepared bodies. Complete C export launches the normal `nativeC` process and emits C. The downstream Clang clock compiles that C into an object. The 15 Core inputs use the same candidate source graphs in both compilers. This isolates compiler work from changes in the library source. Each seed has eight paired trials with eight inner rounds for the in-process clocks. The external compilers have eight blocks per seed. [Core pass, worker and export clocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/compiler.tsv) · [Native compiler clocks and text sizes](downstream.tsv)

| Input, ms | M5 optimizer | M5 complete C export | M5 Clang | Xeon optimizer | Xeon complete C export | Xeon Clang |
| --- | --- | --- | --- | --- | --- | --- |
| Fused Sobel | 0.85 → 0.93 | 14.30 → 14.01 | 45.6 → 56.1 | 2.05 → 2.43 | 10.19 → 10.45 | 86.0 → 113.3 |
| Planar YUV420 | 9.58 → 10.34 | 34.31 → 35.55 | 77.0 → 84.1 | 25.18 → 27.70 | 53.15 → 56.76 | 138.1 → 157.4 |
| Owned UTF‑8 | 1.33 → 1.42 | 22.18 → 23.94 | 51.6 → 63.6 | 3.79 → 4.12 | 25.24 → 26.67 | 89.9 → 113.5 |
| 128-read loop | 1.57 → 1.58 | 14.76 → 14.68 | — | 3.85 → 3.97 | 12.92 → 13.23 | — |

The new planning work costs 6–11% on fused Sobel and 7–8% on planar on M5. On Xeon it costs 14–15% and 8–10%, respectively. Xeon planar is the only complete C export with a repeatable increase above 5%, at 6.2–6.6%. The isolated wide-field pass stays within 2.3% on both hosts. Downstream compilation has a separate cost. Fused Sobel's Clang clock rises by 24–25% on M5 and 31–33% on Xeon. Its native text grows from 1,156 to 2,452 bytes and from 1,402 to 2,620 bytes, respectively. [All Core clocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-typed-loop-bodies/compiler.tsv) · [Downstream samples](downstream.tsv)

## Correctness and scope

Both full Core builds and Lean audits passed at the measured revision, covering 9,879 public theorem declarations. Both CPUs passed 65 typed-lane reference/native frames, three floating-point probes, 934 ordered native frames and 212,992 complete Sobel row comparisons against the release. The row comparisons cover four rounding modes, exceptional operands, short views, complete output bytes, canaries, returned status, `errno` and native floating-point status. Xeon also passed the full loop suite and the standard-library hash and owned UTF‑8 histories, including fatal sanitizers and allocation refusals. [Qualification](qualification.json)

The corpus preserved admission, diagnostics, and all 9,259 C and 5,149 Rust exports across 1,831 frozen inputs. An additional 69 source roots exercised the candidate libraries. All 1,362 downstream compilations of distinct changed outputs passed. The timing comparison uses handwritten Rust as a control. The corpus separately checks the set of Core procedures accepted by the Rust backend. [Corpus counts, flags and toolchains](corpus.json)

## Reproduce

Set `before` and `after` to clean checkouts of the two linked revisions. Start in the checkout containing this report. The release preparation restores all 31 original generated C programs against their own standard library. The new deque phase fixture imports the same production deque source in both revisions. All four arms use the candidate's common controls and stock bytes.

```sh
out=/tmp/vive-typed-loop-comparison
mkdir -p "$out"
report="$(pwd)/benchmarks/results/2026-11-03-typed-loop-bodies"
cd "$after"
awk -F '\t' '$1=="m5" && $2=="20261102" {print $3}' "$report/native.tsv" > "$out/cases"
xargs "$after/benchmarks/bench" prepare --before "$before" --after "$after" --out "$out/prepared" < "$out/cases"
awk '!/^wrap-words-phase-/ && $0!="hash-policy-growing-collisions"' "$out/cases" |
  xargs "$before/benchmarks/bench" prepare --after "$before" --out "$out/released"
for product in "$out"/released/kernels/*; do
  cp "$product/after.c" "$out/prepared/kernels/$(basename "$product")/before.c"
done
./benchmarks/bench check '*' --prepared "$out/prepared" --out "$out/build"
for seed in 20261102 7112026; do
  ./benchmarks/bench run '*' --built "$out/build" --seed "$seed" --blocks 16 --sample-ms 2 --out "$out/native-$seed"
  ./benchmarks/bench study core-indexed-range-planning -- --stage loops --phase costs \
    --before-core "$before/core" --core "$after/core" --all-cases --seed "$seed" --report "$out/clock-$seed.json"
done
```

On the recorded Xeon, pin the timing commands to CPU 6 with `taskset -c 6`. The downstream study accepts the same build and records the original Clang, Clang++ and rustc invocations. Portable JSON retains the raw observations, tool versions and Git revisions. Files named `native-*`, `clock-*` and `downstream-*` have one host and one seed each. [Study commands](../../studies/core/range_planning/README.md)
