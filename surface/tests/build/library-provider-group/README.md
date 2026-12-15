# Frozen-provider native groups

The [group](source.vive) re-exports `run` and defines `raw`. Both call `mix` in the same checked provider. `raw` returns two named scalars for the tag and value. The C caller exercises both symbols with the same four inputs, including an out-of-range argument and an out-of-range result.

## Compile and run the C caller

From the repository root on Linux, use the [built developer tools](../../../BUILDING.md) and a system C compiler. The fresh directory holds the library, individual headers and the umbrella `vive.h`, the API metadata and the manifest.

```sh
scratch=$(mktemp -d)
./vive build-lib surface/tests/build/library-provider-group/source.vive \
  --entries run raw \
  --core-library surface/tests/build/library-provider/provider/root.vive --output "$scratch/lib"
cc -std=c11 -I"$scratch/lib" surface/tests/build/library-provider-group/consumer.c \
  "$scratch/lib/libvive.so" -o "$scratch/caller"
"$scratch/caller"
```

The [caller](consumer.c) exits zero when its assertions pass. A failing assertion returns its source line. Inspect `ok` before reading a payload. The manifest records the selected entry mapping. See the [packaging guide](../../../BUILDING.md) and [distribution notices](../../../../docs/licensing.md#generated-libraries-and-binary-packages) for application builds.

## Build with bundled providers

The [text module](bundled.vive) re-exports `valid` from the [UTF-8 client](../library-provider/utf8.vive) and calls `std.bytes.equal`. Named standard imports select those workers without `--core-library`.
The [C caller](bundled.c) checks a complete and a truncated UTF-8 sequence
and compares two byte slices of equal and unequal lengths.

```sh
scratch=$(mktemp -d)
example=surface/tests/build/library-provider-group
./vive build-lib "$example/bundled.vive" --entries valid equal --output "$scratch/lib"
cc -std=c11 -I"$scratch/lib" "$example/bundled.c" "$scratch/lib/libvive.so" -o "$scratch/caller"
"$scratch/caller"
```

The [native tests](../../component/test_provider_library_group.py) replay the original UTF-8 corpus against each entry by itself and in a group. They also change source and provider files during generation and reject stale publication.

```sh
python3 -m unittest surface.tests.component.test_provider_library_group
```

## Review the recorded Linux run

The [contract](CONTRACT.md), [cases](CASES.json) and [adopted provider cases](ADOPTION.json) define the original qualification. Follow the [recorded protocol](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/library-provider-group/README.md) with its specified revisions to reproduce that study. The [multi-entry provider library report](../../../../docs/research/results/provider-group-native-library-linux.json) identifies the saved observations and their tool provenance.

To inspect the original receipts, use the [artifact restoration workflow](../../../../docs/artifacts/README.md) from the repository root.

```sh
python3 scripts/artifacts.py restore provider-group-native-library-linux --from release
```
