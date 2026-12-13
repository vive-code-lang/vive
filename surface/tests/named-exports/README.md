# Named callable composition

Use `--export-name` to rename a procedure in an emitted module. The original
file keeps its public name. When the procedure needs its defining file, the
product selects it with `pub import`. Keep that file available to the caller.

From the repository root, [build the developer tools](../../BUILDING.md) and
emit [left](left.vive) under the name `apply`.

```sh
scratch=$(mktemp -d)
./vive emit-core-export surface/tests/named-exports/left.vive \
  --entry left --export-name apply --output "$scratch/left.vive"
./vive run "$scratch/left.vive" --entry apply --inputs 3
./vive run surface/tests/named-exports/pair.vive --entry pair --inputs 3
```

The first call returns 4. The [pair](pair.vive) returns `[4,6]`. Both imported
files define a private `step` and publish a `Small` domain. Each caller uses
the domain and helper of its own file.

## Replay the independent histories

The [replay](replay.py) gives four procedures the same export name, `apply`.
Each importer selects its own worker and types. The two clients run unchanged
against these modules. Reference execution and generated C check
[eight bounded arithmetic histories](cases.json) and
[234 combinations](application-cases.json) of the [array](array_compatible.vive)
and [stream](doc_stream_action.vive) policies. A failed call must leave both
native outputs untouched. A deliberate change to the second result checks
that the histories detect a wrong answer.

```sh
python3 -m unittest surface.tests.component.test_named_exports
python3 surface/tests/named-exports/replay.py --cc gcc
python3 surface/tests/named-exports/replay.py --cc clang
```

Each compiler runs at `-O0`, `-O2` and with address and undefined behavior
sanitizers. Install its sanitizer runtime. Use `--lake PATH` to choose the
Lean toolchain. The [application client](application.vive) decodes integer
inputs into Boolean and variant values. Historical rows labeled `trap`
represent ordinary refusal with no result and no scheduler fault here.

## Read the earlier study

The [original DefraDB inputs](https://github.com/vive-code-lang/vive/tree/5902f13e7b043a01e5a9a43a69eb13d57b6902ec/ports/defradb/surface)
and [pinned replay](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/named-exports/README.md)
belong to the earlier [protocol](PROTOCOL.md). Its [saved report](../../../docs/spec/results/surface-named-exports.json)
records the original, reconciled and expanded runs. Independent
[C](../../../docs/spec/results/surface-named-exports-peer.json) and
[Rust](../../../docs/spec/results/surface-named-exports-rust-peer.json)
reports identify their producers and inputs.

```sh
python3 surface/tests/named-exports/evidence.py --check docs/spec/results/surface-named-exports.json
```

See also [grouped exports](../export-groups/README.md) and
[calling a native library](../build/library/README.md).
