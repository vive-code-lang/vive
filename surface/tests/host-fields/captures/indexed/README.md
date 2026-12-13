# Indexed host captures

In [run](candidate.vive), `view row := store.rows[position(n)?]` selects one
row. Two later reads of `row.value` both call the host. The changing getter
returns 2 and 7, and the ready bit adds 1, giving 10. If the index fails, the
worker stops before reading either leaf.

[Run the shared controls](../README.md#run-the-controls) to replay the
[authored cases](CASES.json) with Surface, emitted Core, [accessor
calls](source-accessors.vive), [handwritten Core](direct-core.vive) and Rust.
For the out-of-range entry case, the typed runner rejects 64 when binding
`n:Wide`. The Core control takes a word. It and the native entry refuse before
any getter runs.

Further examples use [an index from an earlier capture](earlier-index.vive),
[a trailing slice of text](trailing-slice.vive) and [two record
indices](two-index.vive). The tests independently exercise an empty outer
slice, an empty inner slice and a valid row.

The [November 12 evidence](EVIDENCE-20261112.md) and
[original guide and producers](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/host-fields/captures/indexed)
record the earlier single-index profile and its diagnostics. Its candidate
and baseline reports can still be inspected with [review_saved.py](review_saved.py).
