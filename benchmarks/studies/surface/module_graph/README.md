# Surface module checking across edits

Run `module-graph` to compare a fresh public `surface/vive api` process with an API request to the persistent native compiler. From the repository root, [build the compiler](../../../../core/README.md#try-it) and use Python 3.11+ and a host C compiler. The study uses a five-module fixture. The root imports a shared dependency directly, through an alias, and through two branches of a diamond. A fifth module is independent of that dependency. Full interfaces, diagnostics, edit revisions and file freshness each have a separate observation. The [case table](CASES.md) records what each edit should affect.

```sh
python3 benchmarks/studies/surface/run.py module-graph --rounds 3 --artifacts /tmp/vive-module-graph
python3 benchmarks/studies/surface/module_graph/reader.py /tmp/vive-module-graph
```

Choose a new artifacts directory for each run. A fresh native frontend process reports process CPU and peak RSS through the existing C launcher. The warm arm measures an API request round trip to a persistent native server. The clock for that arm is elapsed time. Captured files and source revisions come from the same native graph used by the editor.

## What the five roots show

The findings below come from the earlier Python frontend at `84594fca5` and its recorded qualification at `491f972c1`. The native driver above exercises the same edits and records its own revision and clock boundaries in `meta.json`.

A private change to `units.step` made four retained graphs stale and changed their edit revisions. Every public API stayed byte-identical. Widening the shared public domain changed all four affected APIs, including their fingerprints. A private edit in the independent module affected only that module and the root importing it. Changing the declared name of the shared module made its three importers refuse with `S_IMPORT`, each citing its own import at line 2, column 8. Checking that same file on its own produced a valid interface under the new name. Restoring the source bytes restored the original revisions, interfaces and graph freshness.

On each host, all 360 public API invocations matched byte for byte across the four observation paths. Of the 30 root/edit pairs, 27 succeeded and three failed with the expected diagnostic. Fourteen original graphs became stale. The three rejected imports could not produce a new revision. The compiler in that run reconstructed each graph. Its freshness check compares each reachable path and file with the retained input. This fixture has no persisted module-interface cache to corrupt. The broader S4 cache, generic checking and whole-project budget remain open.

## Compiler cost

Medians below include only the 27 admitted root/edit pairs. The fresh process has three samples from each of two workers per pair; the warm command has three. Fresh graph load/check and retained freshness were sampled once per pair. The timings end at the public Surface interface; no generated program executes.

| Operation | M5 Max wall | M5 Max CPU | Xeon 8573C wall | Xeon 8573C CPU |
| --- | ---: | ---: | ---: | ---: |
| Fresh public command | 69.97 ms | 57.65 ms | 86.98 ms | 86.77 ms |
| Warm public command | 2.55 ms | 2.27 ms | 2.87 ms | 2.88 ms |
| Fresh graph read and check | 1.85 ms | 1.63 ms | 2.12 ms | 2.13 ms |
| Retained graph freshness | 91 µs | 89 µs | 84 µs | 85 µs |

Fresh command wall time includes interpreter and compiler startup, output and process exit. CPU sums user and system time per observation before taking the median. Warm calls reuse the imported compiler, then reread, check and serialize a new graph. Peaks reflect live processes. The cold CLI, measured with the existing native launcher, reached 24.56 MiB median on M5 (24.31–24.84) and 19.50 MiB on Xeon (18.75–19.50). The persistent measurement process reached 34.98 and 26.25 MiB respectively. Its RSS is a high-water mark across previous requests and retained graphs. The empty native-launcher control measured 1.23 and 0.75 MiB.

The first Xeon run completed 270 matching commands but returned exactly 25.5 MiB for both cold and warm workers. Linux `wait4` on the direct Python child included its launcher's resident footprint. The second run measured identical output through the smaller native launcher and retained both sets of observations.

At the measured revision the shell entry point started a new Python process for each `surface/vive api` command. An embedding Python tool could import `surface.compiler.cli.main` once and call it repeatedly, as the recorded warm measurement did. This keeps imported Python modules alive and still rebuilds every Surface graph. `Graph.unchanged()` in this study asks about an explicitly retained graph; the public CLI offers neither that retained graph nor a persistent checked-interface cache. Its 84–91 µs is the cost of testing freshness, not the cost of checking a changed program.

Both hosts were shared. M5 used a clean CPython 3.12.13 virtual environment on macOS. Xeon used system CPython 3.12.3 on Linux. Filesystem caches were uncontrolled. The results compare execution paths within each host.

## Inspect the retained runs

A separate release download matched the submitted compressed bytes. All 23 inventory members restored in a new directory. Running the saved reader with Python `-O` on each decoded packet reproduced all 270, 360 and 360 recorded commands with actual reader exits 0.

The source graph and compiler were pinned to `84594fca5`. The qualification used `491f972c1` on both hosts. The first Linux run used `edceff073`. The [release archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-module-graph-20261115.tar.gz) includes all three sets of inputs, raw stdout/stderr, per-command status and resource readings. Its compact receipt files retain each original file's relative name and exact bytes.

```sh
python3 scripts/artifacts.py --from release restore surface-module-graph
packet=.research-cache/evidence/pattern-in-scope/surface-module-graph-20261115
for host in xeon-first xeon m5; do
    python3 benchmarks/studies/surface/module_graph/reader.py "$packet/$host/receipts.jsonl"
done
```

## Measure diagnostics in the persistent editor

Does having eight unrelated erroneous buffers open, rather than eight healthy buffers of the same shape, materially increase the time to diagnose or repair a ninth buffer? Use the native Linux wheel compiler with the same revision as the fixtures. From the repository root:

```sh
python3 -B benchmarks/studies/surface/module_graph/diagnostic_refresh.py /path/to/wheel/vive/libexec/vive/bin/compiler
```

This uses the real `lsp` stdio protocol, with two persistent servers, not the API process above or the snapshot observer. Each edits the same private helper in `left.vive`, then restores it, without touching disk. Peer modules are renamed copies. Eight is a sensitivity case, not a measured editor workload distribution. After one warm-up edit and repair, alternate treatment order for twelve pairs. Time from sending the pre-encoded incremental update through decoding its following document-symbol response: a barrier after all diagnostic publications. Includes pipe transport, client decoding, and that query; excludes startup, file open, validation by the harness, and display.

Compare complete target diagnostics with independent expectations and fresh full-text opens. Reject stale versioned body edits both ways. For the dependency control, open an importer with its provider absent; opening an unsaved provider must clear the unchanged importer's error, and closing it must restore that error. An unrelated erroneous peer's unchanged diagnostic may be omitted or republished, never silently changed. Count publications rather than assuming they measure compiler invocations.

Pursue a narrower refresh **experiment**, not a default change, only if both states' third-lowest paired broken/healthy latency ratio exceeds 1.25 and each median latency difference exceeds 1 ms. Otherwise park this case. In either outcome, preserve the missing-provider control; an incomplete failed graph is not evidence of independence.

### Compare publication only

The [baseline](../../../results/2026-12-12-editor-refresh/README.md) justified testing the [publication-only candidate](publication-only.patch). It changes one decision *after* validation: on a targeted refresh, always publish the changed buffer's current version, but notify peers only when their aggregated diagnostics change. Keep the import graph, missing-provider retry and full refresh unchanged.

In two clean copies of the same source, apply `git apply benchmarks/studies/surface/module_graph/publication-only.patch` to the candidate copy only. Build the same native executable in both: use the [wheel recipe](../../../../python/README.md) and its `vive/libexec/vive/bin/compiler`, or a Lean entry which dispatches `"lsp" :: args` to `Vive.Editor.command args`. Use identical compilers and flags. From the control checkout run:

```sh
python3 -B benchmarks/studies/surface/module_graph/publication_compare.py /path/to/ordinary /path/to/candidate
```

Two blocks use fresh server pairs, reversing process launch order, healthy/broken peer order and initial timed arm. Each state gets twelve matched pairs per block after warm-up. Require exact diagnostic contents, target versions even for unchanged text, full save refreshes, and missing-provider open/close recovery. The expected traffic is nine vs one publication for eight erroneous peers, one vs one for healthy peers. Also run the original `diagnostic_refresh.py` on each binary for fresh-open and stale-edit oracles.

For a latency-driven adoption recommendation, require the tenth of twelve ordered candidate/ordinary ratios below 0.90 **and** a median saving of at least 0.15 ms in both broken-peer edit states in each block. Reject adoption if healthy-peer medians regress by more than 0.10 ms. Reducing notifications alone does not establish lower latency. If the gate fails, retain the experiment without changing production or inferring a safe skip from a failed import graph.
