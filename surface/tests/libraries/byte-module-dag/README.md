# Byte libraries that work together

Use these fixtures when changing imports or passing a byte view across module boundaries. A client can import two libraries that read or edit the same buffer. The diamond fixture goes a step further. Both imports call a common helper and refer to the same declared byte domain. [Sibling client](sibling.vive) · [Diamond client](diamond/source.vive)

## Check the module graph

From the repository root with the pinned Core toolchain, build the tools and run the component tests. They load the sibling client against the current byte libraries and the checked Core byte-order provider, then exercise the diamond client with its own source modules. The tests inspect the public entries and generate both inline and shared calls. Missing dependencies, cycles, private members and borrow permissions have individual cases. [Toolchain setup](../../../../core/README.md#try-it) · [Component tests](../../component/test_byte_module_dag.py) · [Tests for editing a shared dependency](tools/README.md)

```sh
./dev build
python3 -m unittest surface.tests.component.test_byte_module_dag
```

## Check the bytes after each call

The runtime corpus specifies the outputs and final buffer for 19 inputs. These three cases distinguish a successful edit, a returned error and a trap. The caller needs to inspect the bytes after each outcome. [Literal cases](CASES.json) · [Original contract](CONTRACT.md)

| Call | Result | Caller’s final bytes |
| --- | --- | --- |
| `paint_put([1, 2, 3], 0x1234)` | `Ok(2)` after filling three bytes with `0xaa` and writing two in big-endian order | `[0x12, 0x34, 0xaa]` |
| `paint_put([1], 0x1234)` | `Err(0)` because the two-byte write needs more space | `[0xaa]` from the completed fill |
| `twice([254])` | The second increment traps when it tries to narrow 256 to a byte | `[255]` from the first increment |

The [runtime runner](runtime.py) stages the frozen library sources from their [vendor revision](VENDOR.json) and checks the same expected bytes through Core Reference and a C caller. Run it in a checkout whose HEAD, fixtures and built tools stay stable for the duration. It needs the vendor revision available in Git, the pinned Lake on `PATH` and `cc`. After `./dev build`, select a new directory for the report and captured inputs.

```sh
run_dir=$(mktemp -d)
python3 surface/tests/libraries/byte-module-dag/runtime.py "$run_dir/replay" --head "$(git rev-parse HEAD)"
```

## Inspect the original run

The original run used base `867033063` with captured source files matching `004915250` and prebuilt Core tools. Each of its two attempts observed the same 19 inputs across both call strategies, yielding 38 reference and 76 native observations with GCC `-O0`/`-O3`. The saved summary identifies both attempts, the earlier malformed-record failure and the separate document-index replay. [Retention summary](../../../../docs/research/results/source-byte-module-dag-linux.json) · [Release archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/source-byte-module-dag-linux-20261113.tar.gz) · [Original guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/libraries/byte-module-dag/README.md) · [Document-index client](../../algorithms/storage-uvarint/document-index/README.md)

To validate the saved observations, restore the group from the repository root and run the reader on the restored directory. [Release access](../../../../docs/artifacts/README.md#restore-evidence)

```sh
python3 scripts/artifacts.py restore source-byte-module-dag-linux --from release
archive=.research-cache/evidence/pattern-in-scope/source-byte-module-dag-linux-20261113
python3 -O "$archive/review_saved.py" "$archive"
```
