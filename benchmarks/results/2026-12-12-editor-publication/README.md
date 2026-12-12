# Sending fewer editor diagnostics did not clear the latency gate

Keep the production server unchanged. In the [eight-broken-peer workload](../2026-12-12-editor-refresh/README.md), sending only the edited buffer's report reduced notifications from nine to one. It did not remove the cost of rechecking those peers. All four broken-peer median savings were below the required 0.15 ms, and every paired ratio band included parity.

| Broken peers | Ordinary median (ms) | Candidate median (ms) | Median paired ratio | Third to tenth ordered ratio |
| --- | ---: | ---: | ---: | ---: |
| Block 1, break | 0.993 | 0.929 | 0.899 | 0.844-1.091 |
| Block 1, repair | 1.057 | 1.013 | 0.964 | 0.907-1.011 |
| Block 2, break | 0.947 | 0.931 | 0.945 | 0.857-1.030 |
| Block 2, repair | 1.054 | 1.027 | 0.986 | 0.900-1.008 |

Healthy peers sent one report per edit in either arm. Their largest median regression was 0.012 ms. This was a live stdio measurement through a document-symbol response, not a VS Code rendering measurement or an isolated compiler timer. The publication-only test cannot tell whether skipping any recheck would be sound. Do not use a failed import graph as proof of independence.

## Reproduce or inspect

Use the [fixture, patch and frozen decision rule](../../studies/surface/module_graph/README.md#compare-publication-only) at `0efb707dae`. Both native binaries used compiler sources at `65aee0f91c`, the same minimal `lsp` entry and 851 Lean modules. The sole compiler-source difference was the publication condition in `Server.refresh`. Pinned Lean 4.19.0 and shared Lean runtime; host Clang 18, `-O2 -DNDEBUG -fPIC -fwrapv`, runtime-only startup for main. Host: WSL2 x86-64, Intel Core Ultra 9 185H, Python 3.12.7. The first control build exited 1 because a top-level relative Lean source path could not resolve `include_str`; using its absolute path succeeded. Both matched native links exited 0. These builds are not the previously measured release wheel.

`publication_compare.py` exited 0: 192 timed updates, with the expected URI set, version, severity, range, message and source. Equal diagnostics at a new target version still published. A full save refreshed all open documents; an unsaved provider repaired its unchanged importer, closing the provider restored its error, and closing the last owner cleared its unversioned URI. The original `diagnostic_refresh.py` and `lsp.py` navigation and provider sessions each exited 0 on both binaries. The fresh-open and stale-version controls never rely on a lower publication count as evidence of correct state.

From the repository root:

```sh
python3 scripts/artifacts.py restore editor-publication --from release
jq '.summary[] | select(.peers=="broken")' benchmarks/results/2026-12-12-editor-publication/paired.json
```

The [archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/editor-publication-20261212.tar.gz) includes both binary digests, the per-edit times and notification counts, and the two standalone control runs. SHA-256 of `paired.json`: `f1a1f4188c18e7c84ffd98516919beaa6bf51541919e3f4031a074f63e1fbb7c`.
