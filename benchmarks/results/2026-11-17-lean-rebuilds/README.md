# Rebuilding the Vive compiler after a Lean edit

The [study](../../studies/core/lean_rebuild.py) built `vive`, `nativeC`,
`packageCore`, `surfaceCompiler` and `declarations` with Lean 4.19.0 on an
M5 Max. Each run started from a fresh Git archive containing `core/`, built
the tools, repeated the unchanged build and applied five edits in order.
The table compares [e2ad3e507](https://github.com/vive-code-lang/vive/commit/e2ad3e50726557076c2e62b4a86f8cc1279a542e)
and [f383bc594](https://github.com/vive-code-lang/vive/commit/f383bc59456452eff09cd200718e977f91f78040).
The second revision also contains the concurrent Surface record and resource
work. Times are from one run per revision on a development machine with
varying load. The Lake job counts show the change in dependencies directly.

| Edit | Time until the edited module built, seconds | Time until all tools were current, seconds | Lake jobs rebuilt |
| --- | ---: | ---: | ---: |
| Call parser diagnostic | 0.45 → 0.35 | 82.4 → 32.3 | 433 → 102 |
| SSA construction helper | 12.12 → 1.17 | 70.3 → 23.3 | 387 → 92 |
| Transaction protocol rule | 0.66 → 0.67 | 80.6 → 26.9 | 452 → 118 |
| Surface expression diagnostic | 3.07 → 2.95 | 38.0 → 31.2 | 138 → 76 |
| Comment inside the shared invocation declaration | 0.48 → 0.45 | 79.1 → 68.3 | 427 → 429 |

Both diagnostic edits changed one native object and relinked all five tools.
The two helper edits added a `noinline` attribute. Lake rechecked their
consumers and reused the objects and executables. The comment edit tests the
cost of invalidating a shared module with identical executable semantics.
The fresh five-tool build took 124.2 → 102.9 seconds. An unchanged build
took about 0.4 seconds at either revision. These clocks measure building
the Lean compiler itself.

## Why the dependency graph changed

A pass reading `CheckedProc` imports the [checked representation](../../../core/Vive/Core/IR/Program.lean).
The [SSA builder](../../../core/Vive/Core/SSA/Build.lean) imports that
representation and owns the constructors. A change to reaching definitions
now reaches the passes that construct graphs. Readers can reuse their
compiled modules. Within the builder, each opcode can call the same slot
binding functions. The Lean-generated C translation unit for the builder
shrank from 6,109,452 to 624,396 bytes.

The same dependency direction separates symbolic calls from their grammar,
Surface declarations from body parsing, protocol and memory types from
their models, and package codecs from admission. An edit to the actual
shared vocabulary still reaches its consumers. The common-declaration row
measures that cost.

Two trials informed the final code. Moving the entire operand traversal
behind a function call slowed the wide SSA construction probe by about 5%.
The final implementation shares just the slot and word binding operations.
Moving guards earlier in the byte-fold recognizer increased its profiled
Lean compilation from 6.2 to 35.4 seconds. The final revision uses the
original recognizer.

## Repeat the measurements

With the pinned Lake on `PATH`, run these commands in the repository root.
On macOS, use `MACOSX_DEPLOYMENT_TARGET=14.0` with the standalone toolchain.

```sh
python3 benchmarks/studies/core/lean_rebuild.py e2ad3e507
python3 benchmarks/studies/core/lean_rebuild.py f383bc594
```

The [baseline](baseline.jsonl) and [final](final.jsonl) rows record when Lake
reported the edited module built, the complete command time, the number of
rebuilt jobs and native objects, and the names of relinked tools. For a
shorter experiment pass `--cases call ssa`. The [developer workflow](../../../docs/repository-architecture.md#iterate-on-the-compiler)
shows how to build only edited modules or a chosen tool in a working tree.

## Checks on the integrated compiler

A fresh, invalid Lean module selected by `./dev build --changed` reported
the type mismatch and exited 1 in 0.62 seconds. Selecting the corrected
module by path exited 0 in 0.42 seconds. These commands exercise local
feedback. The five-tool measurements above include downstream consumers.

The [wide SSA clock](../../studies/core/range_planning/WideClock.lean)
measures the time the compiler spends building a graph for a Vive procedure.
At widths 128 and 2,048 the final comparison gave 0.422 → 0.404 ms and
10.03 → 9.81 ms per graph, respectively. We took the median of 12
alternating pairs, each measuring 16 constructions, after one warmup pair.
Both versions returned 641 and 10,241 sites. Times varied under host load.

All 2,147 requests from the [FFmpeg replay](../2026-11-17-lexical-calls/README.md)
succeeded. The 5,391 generated artifacts, including 5,210 C units, were
byte-identical to the results at `232ccb688`. This compares output bytes.
The study did not time the resulting application binaries.

The full Lean build, 11,158-declaration proof audit and 37 Core/stdlib
integration clients passed. Paired conformance passed with 263 fixtures,
23 bounded inputs, 58 native storage programs and four native Rust-host
inputs. During a concurrent clean build, the counter probe exceeded its
five-second timeout. Conformance passed in isolation with the existing timeout.

Full Surface discovery exposed a division test that assumed another test
had started the frontend in its worker. Initializing the frontend in the
fixture also fixed the standalone command. Discovery then completed 2,973
cases with 38 skips in 54.7 seconds. Package tests passed with local edits
present after scoping the clean-checkout requirement to retained qualification
reports. Requesting a retained report from the same edited tree exited 1 as
expected. [Test harness revision](https://github.com/vive-code-lang/vive/commit/9fd31c3d6)
