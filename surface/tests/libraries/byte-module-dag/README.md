# Passing byte views through imports

The [sibling client](sibling.vive) first calls an imported [paint function](paint.vive)
that fills the buffer. It then calls `std.be.write` on the same buffer.
If the value fits in two bytes and the buffer has room, the caller receives
`0, 2`. A short buffer returns `1, 0`. A value that is too wide returns
`1, 1`. Both refusals preserve the fill.

<!-- vive:run -->
```sh
./vive run surface/tests/libraries/byte-module-dag/sibling.vive paint_put hex:010203 4660
```

```json
{"status":"ok","result":[0,2],"mutableBytes":[[18,52,170]]}
```

The [diamond client](diamond/source.vive) reaches the
[same increment](diamond/cell.vive) through two imports.
Both calls return the same nominal `Byte` type. Its range check ensures that
`word(value)` fits in the destination byte. If the first byte starts at
254, the first increment writes 255. The second fails and publishes no
result. The earlier byte edit remains visible.

## Replay

```sh
./vive coverage surface/tests/libraries/byte-module-dag/diamond/source.vive twice
python3 -m unittest surface.tests.component.test_byte_module_dag
python3 surface/tests/libraries/byte-module-dag/runtime.py /tmp/vive-byte-graph
```

The [component tests](../../component/test_byte_module_dag.py) exercise
public aliases, private members, changed imports and shared byte and word
providers. The [runtime runner](runtime.py) compares the source and a
relocated bundle with [19 independent rows](CASES.json). Choose a new
directory for generated programs and the Reference and O0/O3 native report.
See the [contract](CONTRACT.md) for what each route observes and
[dependency edits](tools/README.md) for six more cases.

## Inspect the original run

The original run used base `867033063` with captured source files matching `004915250` and prebuilt Core tools. Each of its two attempts observed the same 19 inputs across both call strategies, yielding 38 reference and 76 native observations with GCC `-O0`/`-O3`. The saved summary identifies both attempts, the earlier malformed-record failure and the separate document-index replay. [Retention summary](../../../../docs/research/results/source-byte-module-dag-linux.json) · [Release archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/source-byte-module-dag-linux-20261113.tar.gz) · [Original guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/libraries/byte-module-dag/README.md) · [Document-index client](../../algorithms/storage-uvarint/document-index/README.md)

To validate the saved observations, restore the group from the repository root and run the reader on the restored directory. [Release access](../../../../docs/artifacts/README.md#restore-evidence)

```sh
python3 scripts/artifacts.py restore source-byte-module-dag-linux --from release
archive=.research-cache/evidence/pattern-in-scope/source-byte-module-dag-linux-20261113
python3 -O "$archive/review_saved.py" "$archive"
```
