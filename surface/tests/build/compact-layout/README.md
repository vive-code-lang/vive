# Optional compact native libraries

Use this fixture when changing ELF linker flags. `--link-layout compact` strips ordinary symbols and allows read-only data to share executable pages. The dynamic entry points must remain usable through their generated headers. The [library fixture](../library/README.md) provides a caller with independent expected values.

## Compare two builds

From the repository root on Linux with the [developer tools](../../../BUILDING.md) built, compile the same entry twice. Compare the library bytes separately from the complete bundle, which includes headers, notices and metadata.

```sh
scratch=$(mktemp -d)
source_file=surface/tests/build/library/words.vive
./surface/vive build-lib "$source_file" --entry run --output "$scratch/default"
./surface/vive build-lib "$source_file" --entry run --link-layout compact --output "$scratch/compact"
wc -c "$scratch/default/libvive.so" "$scratch/compact/libvive.so"
python3 -m unittest surface.tests.component.test_native_link_layout
```

The [component test](../../component/test_native_link_layout.py) covers flag selection and failures. To check calls against either artifact, compile [words.c](../library/words.c) with the matching library and include directory. The [full comparison](check.py) also inspects executable segments and dynamic interfaces.

## Recorded qualification

The [paired plan](CONTRACT.md) and [report](QUALIFIED.json) describe four O2 workloads at `8a31168be`. The compact library was 5,832 bytes in each case. The complete bundle saved 8,709–8,789 bytes after accounting for added metadata. The section inventory found zero `.rodata` sections across those optimized examples. See the [original table](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/compact-layout/README.md), [host inventory correction](HOST-INVENTORY.md) and [Linux evidence](../../../../docs/research/results/compact-layout-linux.json) for the conditions.
