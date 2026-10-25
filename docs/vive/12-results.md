# Measured feasibility results

These are executed narrow experiments, not a full compiler or database evaluation. Exact timestamps, inputs, hashes, commands, failures and unrun validations are in the JSON artifacts. Re-run with `./vive experiment all`; results can vary by host.

## Environment

Recorded: 2026-10-24T18:15:57.341391+00:00. Platform: Linux-6.18.54.1-microsoft-standard-WSL2-x86_64-with-glibc2.40. CPU: Intel(R) Core(TM) Ultra 9 185H. Logical CPUs: 6; affinity CPUs: 6.

- rustc: `rustc 1.87.0 (17067e9ac 2025-05-09)`
- clang: `clang version 18.1.8`
- node: `v24.21.0`
- python3: `Python 3.12.7`

## Checked arithmetic artifacts

| Implementation | Target / profile | File bytes | Gzip transfer bytes | Independent fixtures |
| --- | --- | ---: | ---: | --- |
| Vive arithmetic subset via C | native / dev | 5,312 | 2,113 | 27 |
| Vive arithmetic subset via C | wasm / dev | 3,205 | 1,960 | 27 |
| Vive arithmetic subset via C | native / size | 1,848 | 674 | 27 |
| Vive arithmetic subset via C | native / size-unstripped | 2,168 | 751 | Same source, metadata variant |
| Vive arithmetic subset via C | wasm / size | 243 | 200 | 27 |
| Vive arithmetic subset via C | wasm / size-unstripped | 416 | 329 | Same source, metadata variant |
| Vive arithmetic subset via C | native / speed | 1,864 | 688 | 27 |
| Vive arithmetic subset via C | wasm / speed | 255 | 202 | 27 |
| Rust no_std checked reference | native / size | 2,048 | 788 | 27 |

The current native size-profile C-bridge kernel is 1,848 bytes; this ordinary checked-unwrap Rust control is 2,048 bytes. Both search three optimization levels with the same linker and preserve unwind tables. The stronger direct-trap Rust control and throughput tradeoffs are in [the size follow-up](14-size-optimization.md); use that comparison when assessing the language claim. The [original round](results/size-round1.json) did not show a native win. These new kernel results do not establish a smaller complete application.

The Wasm kernel proves a bare arithmetic path works; a Rust-Wasm comparison and complete application footprint are unrun. Native files are shared libraries requiring a loader/caller, not standalone applications. No inspected native artifact has a DT_NEEDED dependency, but its host still counts in complete deployment.

Three build samples per candidate target/profile include frontend and Clang together; this is not check-only latency. Native size now includes three backend attempts per build; development and speed use one. Rust reports one optimization sweep and should not be compared statistically with that distribution. The follow-up measures warm kernel timings; application startup and peak memory remain unmeasured.

## Resource paths and controlled faults

20 expected accept/reject fixtures passed. 9 controlled runtime scenarios ended with zero local live handles and one close attempt per acquired handle. This is local mock accounting, not proof of remote SSH close.

| Scenario | Outcome | Local live handles |
| --- | --- | ---: |
| normal | ok | 0 |
| early-return | early-return | 0 |
| connect-failure | connect failed before ownership | 0 |
| auth-failure | authentication failed | 0 |
| partial-channel-failure | channel initialization failed | 0 |
| work-failure | remote operation failed | 0 |
| close-failure | cleanup-error | 0 |
| close-timeout | cleanup-error | 0 |
| cancellation | cancelled | 0 |

## Synthetic query scheduling

| Workers | Clean median seconds | Warm | Private edit | Public edit |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0.2790 | 0.0011 | 0.0080 | 0.0425 |
| 2 | 0.1573 | 0.0010 | 0.0096 | 0.0460 |
| 4 | 0.1173 | 0.0012 | 0.0144 | 0.0576 |

All clean worker counts produced the same canonical result hash. Warm runs checked zero bodies, private edits one, public contract edits twelve. More workers improved clean synthetic work but increased some small-edit costs. These are process-pool/hash-query measurements, not a real parallel language checker. Three repeats are too few for a broad performance conclusion.

## Unrun validations

Agent/model/token/billing studies; full borrow/effect/resource source checking; resource loops; real SSH; repeated cancellation; production async lowering; real parallel type checking; representative application throughput/startup/peak memory; Rust-Wasm baseline; WASI/components; cross-OS/mobile/embedded targets; candidate full DefraDB port, full integration parity and complete installed footprint. Pinned baseline builds and a scalar operand primitive are tracked separately in [the Defra follow-up](15-defra-baselines.md). These remain required gates, not implied passes.

Raw evidence: [size](results/size.json), [resources](results/resources.json), [parallel](results/parallel.json). Follow-up: [attribution and arithmetic timings](results/size-optimization.json), [layout sharing and solver obligations](results/generic-sharing.json), [cross-profile multiplication/export regressions](results/size-verification.json).

## Documentation browser verification

Chromium opened all 122 documentation pages and checked 48 representative page/theme/viewport combinations, including a 1280x720 laptop. Live Wasm execution, validation, search, menu, theme and reduced-motion behavior passed. [Browser report](results/browser.json).

Firefox passed the mobile dark-mode workbench/search/navigation checks. WebKit could not launch because the host lacks libicudata.so.74; Safari rendering remains unverified. Chrome DevTools MCP was unavailable, so verification used real Playwright-driven browsers. [Cross-browser report](results/cross-browser.json).

The static check validates local file/anchor links and selected text-token contrast, not complete WCAG conformance. Keyboard and geometry checks do not replace assistive-technology testing. [Site integrity](results/site-integrity.json).

The visual overview additionally passed result-value comparisons against the raw JSON, profile/layout controls, 100-dossier filtering and empty states, keyboard activation, real Wasm boundary inputs, and no-JavaScript content checks. Chromium and Firefox each checked ten light/dark viewport combinations down to 320px; all observed requests remained on the local origin. [Overview Chromium report](results/overview-chromium.json), [overview Firefox report](results/overview-firefox.json). These checks do not constitute a complete accessibility or real-device audit.
