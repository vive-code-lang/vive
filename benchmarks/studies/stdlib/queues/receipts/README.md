# Queue measurement inputs

The heap and document-window studies recompute their summaries from these original Vive measurements. The files retain their historical relative paths under `core/bench/`. The heap TSVs and application summary use lossless gzip compression here.

| Directory | Source revision | Observations |
| --- | --- | --- |
| `heap-append/` | `891a340f10061f0765eb85cb5f622b58752b64db` | Paired lifecycle timings and allocator traces for backing placement, trim thresholds and priority operations |
| `deque-window/results/split-entry/` | `891a340f10061f0765eb85cb5f622b58752b64db` | Paired component timings and the three compiled symbol inventories |
| `deque-window/results/` | `9fce11ce460baa410b680541cb0630f862514219` | Complete component timing rows, width-65 instruction counts and the application’s matched block medians, outcomes and executable sizes |

The measurements and report are original Vive project material. They carry the project's Apache 2.0 license with the LLVM exception. [License](../../../../../LICENSE) · [Notices](../../../../../NOTICE)
