# Native builds from frozen providers

The [client](source.vive) declares `import proc mix`. Select the public worker in the [provider](provider/root.vive) with `--core-library`. The compiler checks the binding and generates C from the same captured files. The caller expects 42 and 44 for inputs 0 and 1 and checks failure on 30 and 101. The [native tests](../../component/test_provider_library_group.py) exercise temporary edits and redirected symlinks during compilation and publication.

## Compile and run the C caller

From the repository root on Linux, use the [built developer tools](../../../BUILDING.md) and a system C compiler. The fresh directory holds the library, `vive_entry.h`, the API metadata and the manifest.

```sh
scratch=$(mktemp -d)
./vive build-lib surface/tests/build/library-provider/source.vive \
  --entry run \
  --core-library surface/tests/build/library-provider/provider/root.vive --output "$scratch/lib"
cc -std=c11 -I"$scratch/lib" surface/tests/build/library-provider/consumer.c \
  "$scratch/lib/libvive.so" -o "$scratch/caller"
"$scratch/caller"
```

The [caller](consumer.c) exits zero when its assertions pass. A failing assertion returns its source line. Inspect `ok` before reading a payload. The manifest records the selected entry mapping. See the [packaging guide](../../../BUILDING.md) and [distribution notices](../../../../docs/licensing.md#generated-libraries-and-binary-packages) for application builds.

## Review the recorded Linux run

The [contract](CONTRACT.md), [cases](CASES.json) and [fixture corrections](CORRECTIONS.md) define the original qualification. Follow the [recorded protocol](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/library-provider/README.md) with its specified revisions to reproduce that study. The [provider library report](../../../../docs/research/results/provider-library-linux.json) identifies the saved observations and their tool provenance.

To inspect the original receipts, use the [artifact restoration workflow](../../../../docs/artifacts/README.md) from the repository root.

```sh
python3 scripts/artifacts.py restore provider-library-linux --from release
```
