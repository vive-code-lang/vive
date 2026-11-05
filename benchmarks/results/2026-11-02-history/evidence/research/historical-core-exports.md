# Core export cost across six historical compiler changes

Six source-backed studies ran 798 fresh compiler processes, 136 whole-process Callgrind observations and 133 protected export or refusal checks on a dedicated Linux Xeon. Each study includes its original compiler pair and the pre- and post-unification issuers. The private-call study also includes the intermediate bounded-context compiler. These clocks and instruction counts cover compilation. They are independent of the native time taken by the generated procedure.

| Original study and scope | Selected pre → post child CPU | Post/pre guest Ir |
|---|---:|---:|
| Call copies, 39-source DefraDB wide genesis | 55.5 → 76.0 ms | 1.461× |
| Contextual private calls, 1,024 alternating literal calls | 22.5 → 28.0 ms | — |
| Foreign workers, HTML conversion | 16.0 → 21.6 ms | 1.546× |
| Label conditions, 23-root Matroska stream | 38.3 → 59.7 ms | 1.786× |
| Ordinary bindings, explicit wide caller | 13.5 → 17.7 ms | — |
| Recursive resource equations, PNG export | 8.3 → 9.9 ms | 1.344× |

The call-copy repair at `d67d03688` cut whole-compiler instructions for the wide export by 1.7% relative to `1cc730a0a`. Across unification the emitted wide C decreased from 236,405 to 235,554 bytes while compiler instructions increased from 480.0M to 701.5M. The post compiler invoked its checked optimizer once and spent 213.7M inclusive instructions in it. The single-root HTML and PNG requests also invoked it once, with 69.3M and 19.3M inclusive instructions. Their detailed profiles and the original repair/control measurements are in the raw data. These inclusive costs overlap their nested passes.

The 23-root Matroska batch emitted 350,424 bytes of C before unification and 350,513 after it. The whole compiler executed 246,072,814 and 439,510,458 instructions respectively. The post compiler prepared and optimized a specialized graph for each root. Across the 23 invocations, `Core.Optimizer.run` used 195,539,654 inclusive instructions. Its initial per-procedure simplification loop used 104,276,693, its later procedure-plan map used 51,417,095, and 45 input-plan analyses used 29,134,410.

A separate Lean reader used the same checked root specializer as the exporter. It counted 192 concrete procedure visits and 58 distinct declarations plus checked instruction arrays. The same `ebml_vint`, `ebml_width` and `ebml_uint` bodies occurred in 14 roots each. This identifies repeated input to the optimizer. A reusable analysis must also agree on the incoming facts that affect that analysis and preserve each root’s grants and ABI.

The contextual and ordinary-call histories originally measured process CPU and wall time. The resource-equation receiver preserves the failed `Node<Ticket>` export and its diagnostic alongside successful recursive owners. Run any of the six `core-*-exports`, `core-clang-call-copies`, `core-contextual-private-calls` or `core-ordinary-bindings` selections with `--full` for its complete source matrix. Add `--case matroska --closure-census` to `core-label-condition-exports` to reproduce the checked-body census. [Raw observations and profile attribution](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/historical-core-exports.json.gz)

The repeated checked analysis across the 23 Matroska roots is tracked in [issue #226](https://github.com/vive-code-lang/vive/issues/226).
