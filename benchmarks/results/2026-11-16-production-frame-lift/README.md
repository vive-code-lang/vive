# Production Surface frame lift

All 4,311 procedure implementations in the physical production inventory now use Surface. This migration moved 1,520 stdlib, 557 DefraDB and 2,100 FFmpeg bodies. Another 134 already used Surface. The inventory contains 682 physical files and five ordinary Surface modules. It excludes independent controls, test fixtures and historical source. The 665 changed files retain their original paths, imports, frame signatures, data declarations, trusted host bindings and assembly providers. [Baseline](https://github.com/vive-code-lang/vive/tree/5829dba0b02769b14998b22ce41e462879da5f14) · [Qualified source](https://github.com/vive-code-lang/vive/tree/517d9b739bc92cb3962040987574affb280abb5c)

## What changed in lowering

A physical word assignment can give the expression its destination. For example, `crc = crc ^ octet;` emits one XOR into `crc`. Checked addition must first compute the sum in a temporary. Its overflow check reads the original operand, and a caller may inspect the original destination on refusal. Common comparisons in a frame guard lower directly to the original success and failure edges. Structured source recovered 3,340 conditionals and 203 loops. Procedures with shared continuations, generic ownership or explicit cleanup can still name their labels and place operations. [CRC worker](../../../core/std/crc32_portable.vive) · [Guard semantics](../../../surface/spec/SPEC.md#physical-frame-procedures)

The comparison parsed the original and final modules with the Lean frontend. All 6,359 declaration headers matched. All procedure instructions, operands, destinations, local types, ordering and branch targets matched after resolving labels to instruction indices, normalizing word literal spelling, and joining equivalent local declarations. The public checker accepted all 682 roots in both forms. The sequential transfer fixture used its model provider. The threaded fixture used the codec module with its test bindings. Both producer and consumer emitted identical C. The 12 callers that previously held back lifts also emitted identical C. [Previous qualification](../2026-11-16-surface-lift/README.md)

## Native runtime

Both hosts independently exported the final source. All 36 benchmark workers produced the same C as the baseline. For each architecture the corresponding object text sections matched byte for byte. All 117 workload shapes matched the native correctness controls. The suite interleaved eight paired blocks per shape with the same inputs, driver, compiler and flags on each host. The ratio below is the median across the per-shape median Surface/Core time ratios. Individual timings vary even for identical instructions.

| CPU | Clang | Shapes | Surface / Core runtime |
| --- | --- | ---: | ---: |
| M5 Max | Apple 21.0.0 | 117 | 1.0006 |
| Xeon Platinum 8573C | Ubuntu 18.1.3 | 117 | 1.0001 |

The Linux Rust CRC control needed GCC’s installed CPU detection object to resolve the native provider’s CPU dispatch. Both Vive arms used the same Clang flags and runtime. Timings cover the suite workloads. The full-corpus comparison also covers private and generic procedure bodies without assigning them individual runtime measurements.

## Compile and rebuild time

The table shows elapsed milliseconds. Each fresh check and C export started a new compiler process and used 12 alternating paired trials. Package timings use seven cold caches per form. The edit changes the polynomial in the private CRC helper. The checked and rebuilt member is the same in both forms.

| Workload | Operation | M5 Core | M5 Surface | Xeon Core | Xeon Surface |
| --- | --- | ---: | ---: | ---: | ---: |
| CRC | check | 25.4 | 25.6 | 39.6 | 40.0 |
| CRC | export | 27.5 | 26.6 | 46.6 | 46.6 |
| QOI | check | 28.2 | 29.5 | 45.4 | 47.1 |
| QOI | export | 29.1 | 30.0 | 47.0 | 48.5 |
| GraphQL point | check | 36.1 | 37.4 | 66.6 | 67.6 |
| GraphQL point | export | 64.9 | 64.2 | 127.4 | 128.8 |
| CRC package | cold | 298.5 | 298.3 | 218.3 | 203.9 |
| CRC package | noop | 168.0 | 167.2 | 63.1 | 64.7 |
| CRC package | edit | 272.6 | 279.6 | 166.8 | 170.5 |

Whole-module checking used 24 independently admissible library word procedures replicated under distinct names. Each size used seven alternating trials, including CLI startup.

| Procedures | M5 Core ms | M5 Surface ms | Xeon Core ms | Xeon Surface ms |
| ---: | ---: | ---: | ---: | ---: |
| 64 | 27.0 | 27.6 | 45.2 | 47.5 |
| 256 | 34.7 | 38.8 | 62.3 | 71.3 |
| 1024 | 69.9 | 82.8 | 134.9 | 170.9 |

## Source size

Counting complete physical files with `o200k_base` gives 958,500 Core-baseline tokens and 1,076,608 after the lift (12.3% more). Structured loops and branches reduce repeated label text. Explicit frame boundaries, argument punctuation and named call continuations still cost tokens. This migration establishes execution parity. The measured source-size cost is a separate frontend design target.

Restore the raw host timings, scaling samples, compiler observations, token counts and corpus checks with `python3 scripts/artifacts.py restore production-frame-lift-20261116 --from release`. The [benchmark runner](../../README.md) accepts `'*'` to exercise all 117 workload shapes. Export the baseline and final worktrees separately with `bench prepare '*'` to use the source from each revision. Compare their worker C files, then place both in the same prepared directory for paired native checks and timing.
