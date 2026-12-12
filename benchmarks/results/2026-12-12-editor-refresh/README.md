# Persistent editor diagnostics with unrelated errors

Eight unrelated buffers with a name error added about 1 ms to a one-character edit in a ninth buffer on this host. Every edit republished all eight unchanged errors. Try suppressing redundant publications before changing which documents the server checks. This was a comparison of **buffer states in the same compiler**, not a measurement of a proposed optimization.

| Edit to private helper | Eight healthy peers, median ms | Eight erroneous peers, median ms | Median paired ratio (broken/healthy) | Third to tenth ordered ratio |
| --- | ---: | ---: | ---: | ---: |
| Break | 0.296 | 1.296 | 4.426 | 4.158-4.705 |
| Repair | 0.350 | 1.392 | 3.952 | 3.654-4.292 |

The preselected investigation gate was a median difference over 1 ms and a third-lowest paired ratio over 1.25 for **each** state. The absolute differences were 1.0001925 and 1.041892 ms; the break cleared the gate by less than one microsecond. Treat the absolute threshold as marginal, not a reproducible latency floor. The observations do not separate revalidation from serialization, transport, or client decoding. They measure neither typical open-buffer counts nor visible VS Code latency.

## What ran

- [Runner, gate and replay instructions](../../studies/surface/module_graph/README.md#measure-diagnostics-in-the-persistent-editor) at `1d67c6a124`. Native Linux x86-64 `compiler lsp` from [wheel CI run 48904732096](https://github.com/vive-code-lang/vive/actions/runs/48904732096), embedded source revision `5381906282877b20108874a9dca625b0ff98beca`, Lean 4.19.0. The binary SHA-256 is in the raw receipt. WSL2, Intel Core Ultra 9 185H, Python 3.12.7. No VS Code GUI or external cache flush.
- One stdio server per arm remained alive across all edits. Both opened the same nine files, then received incremental unsaved edits to the [named-export helper](../../../surface/tests/named-exports/left.vive). After a discarded warm-up pair, 12 pairs per state alternated arm order. Wall time starts before the pipe write and ends after the following document-symbol response, so all prior diagnostic publications have been received. The target always published once; healthy peers never republished, and erroneous peers each republished once per edit. This is a protocol count, not a compiler invocation count.
- `diagnostic_refresh.py` exited 0. All 48 timed observations matched fresh target diagnostics and the independent expected code, message, severity and UTF-16 range. No stale peer diagnostics changed. Four stale versioned body-edit requests were refused and both current-version controls succeeded. Repair cleared the error; disk sources were unchanged.
- A separate importer initially reported `S_IMPORT`. Opening its missing provider in an unsaved buffer cleared the error without a new importer version. Closing that provider restored the original diagnostic, with no provider on disk. Do not infer independence from a failed graph's missing dependency edges.

## Inspect the samples

From the repository root, restore the [immutable timing receipt](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/editor-refresh-20261212.tar.gz):

```sh
python3 scripts/artifacts.py restore editor-refresh --from release
jq '{summary, count:(.samples|length), reports:(.samples|group_by(.peers)|map({peers:.[0].peers, counts:(map(.publications)|unique)}))}' benchmarks/results/2026-12-12-editor-refresh/observations.json
```

Receipt SHA-256: `da53b4e4afa613d0a991952384dede280b14f99f173eb7df4afa9acf84ae306e`.
