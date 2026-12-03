# Callable native libraries

Use the word-span case to check the generated C header against a caller that supplies its input at runtime. The caller sums a slice of three words, then checks the empty slice and overflow. It also verifies that the call preserves the backing array.

## Compile and run the C caller

From the repository root on Linux, use the [built developer tools](../../../BUILDING.md) and a system C compiler. The fresh directory holds the library, `vive_entry.h`, the API metadata and the manifest.

```sh
scratch=$(mktemp -d)
./surface/vive build-lib surface/tests/build/library/words.vive \
  --entry run --output "$scratch/lib"
cc -std=c11 -I"$scratch/lib" surface/tests/build/library/words.c \
  "$scratch/lib/libvive.so" -o "$scratch/caller"
"$scratch/caller"
```

The [caller](words.c) exits zero when its assertions pass. A failing assertion returns its source line. Inspect `ok` before reading a payload. The manifest records the selected entry mapping. See the [packaging guide](../../../BUILDING.md) and [distribution notices](../../../../docs/licensing.md#generated-libraries-and-binary-packages) for application builds.

## Review the recorded Linux run

The [contract](CONTRACT.md), [cases](CASES.json) and [symbol correction](SYMBOL-CORRECTION.md) define the original qualification. The [full runner](check.py) includes additional builds and refusal controls. Follow the [recorded protocol](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/library/README.md) with its specified revisions to reproduce that study. The [native library report](../../../../docs/research/results/native-library-linux.json) identifies the saved observations and their tool provenance.

To inspect the original receipts, use the [artifact restoration workflow](../../../../docs/artifacts/README.md) from the repository root.

```sh
python3 scripts/artifacts.py restore native-library-linux --from release
```
