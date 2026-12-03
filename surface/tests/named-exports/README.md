# Named callable composition

Use `--export-name` to give an emitted Core procedure a public name that another Core file can import. The Surface function keeps its original name and API. With shared emission, helpers are private to their defining module. The [component tests](../component/test_named_exports.py) exercise collisions and invalid names.

## Emit a named procedure

From the repository root after [building the developer tools](../../BUILDING.md), emit the [left function](left.vive) as `left_entry` and check the result.

```sh
scratch=$(mktemp -d)
./surface/vive emit-core-export surface/tests/named-exports/left.vive \
  --entry left --export-name left_entry --calls shared --output "$scratch/left.vive"
core/.lake/build/bin/vive check "$scratch/left.vive"
python3 -m unittest surface.tests.component.test_named_exports
```

For several entries from one graph, see [grouped exports](../export-groups/README.md). To call from C, use the [native library guide](../build/library/README.md).

## Inspect the composition study

The [array check](array_compatible.vive) and [stream policy](doc_stream_action.vive) are frozen inputs from the [DefraDB port at `5902f13e7b`](https://github.com/vive-code-lang/vive/tree/5902f13e7b043a01e5a9a43a69eb13d57b6902ec/ports/defradb/surface). The [replay](replay.py) emits both from this directory and links them into the [same client](application.vive).

The [protocol](PROTOCOL.md) defines eight helper cases and 234 combinations of two modules. The [saved report](../../../docs/spec/results/surface-named-exports.json) distinguishes the original, reconciled and expanded Core runs. Each used reference execution and C callers with sentinel outputs to check failure after a successful first call. Run the [report reader](evidence.py) to check the saved observations.

```sh
python3 surface/tests/named-exports/evidence.py --check docs/spec/results/surface-named-exports.json
```

For a new run of that protocol, follow the [pinned replay instructions](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/named-exports/README.md) with matching tool and source revisions. Independent [C](../../../docs/spec/results/surface-named-exports-peer.json) and [Rust](../../../docs/spec/results/surface-named-exports-rust-peer.json) reports identify their own producers and inputs.
