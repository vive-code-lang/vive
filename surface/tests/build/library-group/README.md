# Native export groups

Use this fixture when changing the mapping from public names to native symbols. The caller includes four generated headers and tests a bounded addition, a binary flag, two scalars projected from a `Result` and a byte lookup. The selected names must be distinct, including after case folding for header filenames.

## Compile and run the C caller

From the repository root on Linux, use the [built developer tools](../../../BUILDING.md) and a system C compiler. The fresh directory holds the library, individual headers and the umbrella `vive.h`, the API metadata and the manifest.

```sh
scratch=$(mktemp -d)
./vive build-lib surface/tests/build/library-group/plain.vive \
  --entries increase flip choose at --output "$scratch/lib"
cc -std=c11 -I"$scratch/lib" surface/tests/build/library-group/plain.c \
  "$scratch/lib/libvive.so" -o "$scratch/caller"
"$scratch/caller"
```

The [caller](plain.c) exits zero when its assertions pass. A failing assertion returns its source line. Inspect `ok` before reading a payload. The manifest records the selected entry mapping. See the [packaging guide](../../../BUILDING.md) and [distribution notices](../../../../docs/licensing.md#generated-libraries-and-binary-packages) for application builds.

The [second group](modules/entry.vive) re-exports two public workers under the names used by its [C caller](modules/consumer.c). The private helper stays in the defining module.

Run the [native tests](../../component/test_native_library_group.py) from the repository root to exercise both groups and the five single-entry callers.

```sh
python3 -m unittest surface.tests.component.test_native_library_group
```

## Review the recorded Linux run

The [contract](CONTRACT.md), [cases](CASES.json) and [module correction](CORRECTIONS.md) define the original qualification. Follow the [recorded protocol](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/library-group/README.md) with its specified revisions to reproduce that study. The [multi-entry library report](../../../../docs/research/results/group-native-library-linux.json) identifies the saved observations and their tool provenance.

To inspect the original receipts, use the [artifact restoration workflow](../../../../docs/artifacts/README.md) from the repository root.

```sh
python3 scripts/artifacts.py restore group-native-library-linux --from release
```
