# Measured feasibility results

The feasibility study measured arithmetic kernel size, cleanup after simulated SSH failures and the cost of checking a synthetic query graph. The linked reports record each experiment’s inputs and environment. To repeat a run, follow the [experiment guide](../../experiments/README.md) in a disposable checkout. The runner writes into the same paths as the retained reports.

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

In this run the native kernel compiled through C occupied 1,848 bytes. The Rust control using checked arithmetic and `unwrap` occupied 2,048 bytes. Both builds tried three optimization levels with the same linker and kept unwind tables. The [original round](results/size-round1.json) records the earlier builds. The [size follow-up](14-size-optimization.md) compared a Rust control using direct traps and measured throughput.

The Wasm artifacts are bare arithmetic modules. The native artifacts are shared libraries. A complete deployment would also include the host that loads and calls the kernel.

Each Vive target and profile had three build samples timed from the frontend through Clang. Each native size build tried three optimization levels. The development and speed builds used one level. The Rust report timed a single sweep over optimization levels. [Build samples](results/size.json)

## Resource paths and controlled faults

The resource checker matched expectations for 20 accepted and rejected programs. In 9 scenarios the simulated driver attempted to close each acquired handle once and finished with zero live local handles. The [SSH study](07-resources-and-ssh.md) explains which outcomes require an observation from the remote service.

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

The synthetic checker ran queries in a process pool. Clean runs produced the same result at every worker count. A warm run checked zero bodies, a private edit one and a public contract edit twelve. Each value is the median of three wall times in seconds. More workers shortened the clean runs and lengthened some edits. [Workload and samples](results/parallel.json)

## Unrun validations

At this stage the team still needed to test source checking for borrows, effects, resource loops and concurrent tasks, including real SSH connections and repeated cancellation. It also needed a Rust Wasm baseline and tests for WASI, components, other operating systems, mobile and embedded targets. The application questions covered agent task cost, database parity, throughput, startup, peak memory and installed size. The [DefraDB follow-up](15-defra-baselines.md) measured pinned baseline builds and a single arithmetic operation.

The primary reports cover [size](results/size.json), [resources](results/resources.json) and [scheduling](results/parallel.json). The follow-up reports cover [size attribution and arithmetic timings](results/size-optimization.json), [layout sharing and solver obligations](results/generic-sharing.json) and [multiplication and exports across profiles](results/size-verification.json).

## Documentation browser verification

The [original Chromium run](https://github.com/vive-code-lang/vive/blob/dab5e9b968d55ea0c5eabfc642de5db5e191b610/docs/vive/results/browser.json) visited 122 pages. The report in this checkout records 307 opened pages, 48 combinations of page, theme and viewport, and 0 errors. [Browser report](results/browser.json)

The mobile Firefox run covered the Wasm workbench, search, navigation and horizontal overflow in dark mode. WebKit failed to launch because its host lacked `libicudata.so.74`. [Cross-browser report](results/cross-browser.json)

The static check covered local links, anchors and selected text contrast ratios on its build. [Site report](results/site-integrity.json)

The overview checks compared displayed measurements with the raw reports. They exercised profile selection, filtering the 100 dossiers, keyboard controls, Wasm boundary inputs and the page with JavaScript disabled. The Chromium and Firefox reports include the tested viewports and themes. [Chromium](results/overview-chromium.json) · [Firefox](results/overview-firefox.json)
