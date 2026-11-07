# Keep single-worker and unit emission in the current Lean module

The proposed file split in #10 helps a developer editing unit assembly and costs a developer editing one function. On current Core the original motivating context-call analysis runs in the checked optimizer pipeline, upstream of both. The per-function code already takes a checked `WorkerPlan`. We declined the file split and kept the existing renderer API.

| Change and restore | Current module, seconds | Split modules, seconds | Result |
| --- | ---: | ---: | --- |
| Unit assembly, round 1 | 5.00 / 4.30 | 3.37 / 3.66 | Editing declarations and assembly avoids recompiling function bodies. |
| Unit assembly, round 2 | 4.91 / 4.79 | 3.34 / 3.36 | The second round reverses the build order. |
| Single-function emission, round 1 | 4.30 / 4.31 | 5.32 / 4.91 | A function edit also rebuilds the dependent unit module. |
| Single-function emission, round 2 | 4.79 / 4.50 | 4.82 / 4.59 | Both builds take a similar time in this round. |

Times are warm `lake build nativeC` wall time on Apple M5 Max, Lean 4.19.0, from `8edfe3701`. The unit edit changed the separator in the generated C preamble. The function edit added a C comment to a rendered function. Each edit was built and restored separately. Among 23 non-merge commits that changed executable lines in this file with `WorkerBody.render` present on both sides, five touched only unit assembly, eleven only per-function code, and seven both. These counts explain the decision without predicting a future edit mix. [Current renderer](https://github.com/vive-code-lang/vive/blob/8edfe3701/core/Vive/Core/Native/WorkerBody.lean#L504) · [Context-call specialization](https://github.com/vive-code-lang/vive/blob/8edfe3701/core/Vive/Core/Optimize/Pipeline.lean#L148) · [Historical edit clocks](../2026-11-02-history/evidence/research/core-organization-edits.md)

With the temporary timing edits restored, all four exported C files and their four Clang objects were byte-identical across the two layouts. The WavPack client matched all 10,752 observations, including 2,516 refusals with visible writes. The joined-worker host passed spawn, refusal, partial-write and fallback checks in optimized and sanitized builds under both layouts. On macOS, the host’s pthread-create interception used a compile-time symbol redirect in place of the Linux linker flag. These are binary and behavioral checks. No runtime speedup was measured.

Restore `core-worker-emission-rebuild` with `python3 scripts/artifacts.py restore core-worker-emission-rebuild --from release` for the trial patch, sixteen build times, changed-commit classification and client results. [Raw qualification](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-worker-emission-rebuild-20261106.tar.gz)
