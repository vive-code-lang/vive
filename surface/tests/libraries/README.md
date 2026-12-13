# Checked Core word calls

Use this corpus when a Surface function calls a checked Core provider. Start with the [Surface client](program.vive) and [Core provider](library.vive). In `direct`, the bodyless declaration `probe(n:Input) -> Result[Value,Error]` binds the public Core procedure `probe`. In `ordered`, the provider takes its input words in a different order. Surface evaluates the arguments in source order and places each copy by formal name. The provider can change its copy while the caller retains its value. [Binding rules](../../spec/SPEC.md#s-library-001) · [Composition rules](../../spec/SPEC.md#s-module-023)

## Check a binding

Run these commands from the repository root after [building the compiler](../../README.md). The component test uses explicit provider declarations to check accepted and refused bindings. The CLI example queries the actual provider, emits an import relative to the generated file, and checks that file with Core.

```sh
python3 -m unittest surface.tests.component.test_library_calls
work=$(mktemp -d)
fixtures=surface/tests/libraries
./surface/vive emit-core-export "$fixtures/program.vive" \
  --core-library "$fixtures/library.vive" --core-query compiled \
  --entry direct --output "$work/client.vive"
core/.lake/build/bin/vive check "$work/client.vive"
```

Repeat emission and admission after a provider edit. The generated file imports the provider by path, so its behavior depends on the provider source at load time. Native execution of a foreign leaf also needs a grant for its declaring module. [Building with providers](../../BUILDING.md) · [Standard library provider table](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/README.md#choose-a-module-and-provider)

## Replay the word corpus

The [independent oracle](oracle.py) specifies 176 inputs for argument placement, shared output slots, loops, repeated calls and value isolation. The [replay](replay.py) emits each entry with `inline` and `shared`, checks the generated Core, and compares its reference and native outputs with the oracle. It checks an ordinary `Err(0)` as a returned value. When a domain guard traps, the native caller checks that its output sentinels survive.

Use the [Core toolchain](../../../core/lean-toolchain) and a system C compiler with AddressSanitizer and UndefinedBehaviorSanitizer runtimes. Select `--cc clang` or `--cc gcc`. If Lake is outside `PATH`, supply its absolute path.

```sh
work=$(mktemp -d)
python3 surface/tests/libraries/replay.py --lake lake --cc gcc \
  --artifacts "$work/words" --report "$work/words.json"
```

Expect exit zero and `passed: true` in the report. For a failure, match the failing label to its `.stdout` and `.stderr` files in `$work/words`. The native profiles are O0, O2 and ASan/UBSan. The runner also tests nine source refusals, a changed input declaration, a provider body edit and reversed arguments in an admitted Core call. The output directory must be fresh.

## Choose a related fixture

| Behavior changed | Fixture |
| --- | --- |
| Reconstruct a missing payload from a singleton domain | [Singletons](singletons/README.md), selected with `--suite singletons` |
| Provider mutation or consumption of copied inputs | [Writeback](writeback/README.md) · [Consumed words](consumed-words/README.md) |
| Named alternatives, stored variants or finalization across a guard | [Multi-output declarations](multi-output/admission/CANDIDATE.md) · [Stored-variant reference and native check](variant-results/check.py) |
| Read bytes or words by index, or pass an input to an imported helper | [Bytes](byte-values/README.md) · [Words](word-spans/README.md) · [Byte imports](byte-module-dag/README.md) |
| Write, lend, or traverse a mutable buffer | [Mutable bytes](mutable-bytes/README.md) · [Stores](byte-stores/README.md) · [Reborrows](byte-reborrows/README.md) · [Traversal](scoped-byte-traversal/README.md) |
| Validate source text or parse a packet | [UTF-8](utf8/README.md) · [AV1](borrowed-bytes/av1/README.md) |

The [holdout runner](holdouts.py) adds symbol collisions, zero Bool/error values, Core faults and missing foreign grants. Its cases were written after implementation. Keep those observations separate from the original oracle when reporting a run. The [original bridge contract](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/libraries/README.md) describes the narrower initial profile.
