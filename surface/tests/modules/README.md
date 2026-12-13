# Bounded module acceptance corpus

Use the [entry fixture](fixtures/entry.vive) to test how the loader resolves declarations across files. It imports [units](fixtures/units.vive) twice, as `u` and `again`. The public functions `run` and `alias` accept the same nominal type, `units.N`. The `diamond` function reaches the same declaration through two other modules. The declaration `other.N` has its own identity even when its bounds match. [Module lookup](../../spec/SPEC.md#s-module-001) · [Composition by procedure](../../spec/SPEC.md#s-module-023)

## Check lookup and dependency edits

From the repository root after [building the compiler](../../README.md), inspect the public contract and run the focused component tests.

```sh
./vive signature surface/tests/modules/fixtures/entry.vive --entry run
python3 -m unittest surface.tests.component.test_modules \
  surface.tests.component.test_module_edits surface.tests.component.test_module_io
```

The signature reports `n` as `u.N` and the result as `Result<u.N,u.E>`. The bounds of those names come from the imported declarations. An edit to the private `step` in `units.vive` can change `run(0)` from `Ok(1)` to `Ok(2)` without changing this signature. The edit tests check the revision of the entire loaded graph so an earlier edit request becomes stale after that change. [Edit cases](edit-cases.json) · [Edit tests](../component/test_module_edits.py)

For a lookup defect, inspect the declared module name and the path relative to the entry's parent. An import of `pkg.types` selects `pkg/types.vive`. If the file declares a module name, it must be `pkg.types`. Check [lexical resolution](lexical/README.md) for shadowed names, [forwarders](forwarders/README.md) for bound literals, [named outcomes](outcomes/README.md) for constructor lookup, and [resources](resources/README.md) for provider and finalizer scope.

## Source file availability

`import std.bit_count` selects the installed standard module. A quoted `import "std/bit_count.vive" as local` selects a file relative to the importer. An edit snapshot tracks both files in either import order.

The [filesystem test](../component/test_module_io.py) checks reads and later freshness checks separately in child processes. It exercises regular files, symlinks, FIFOs and directories. If a source file cannot be read, the request reports `S_IMPORT` at the import directive, or at the start of the file for the entry itself. This includes FIFO and directory inputs. A mismatched module name or conflicting import qualifier also reports `S_IMPORT`. Replacing a loaded file with a FIFO, or retargeting an import to another file with identical bytes, makes the earlier snapshot stale. A child timeout fails the test. FIFO coverage requires `os.mkfifo`.

The [original packet](io-cases.json) records a size refusal for IO09. The current test accepts the oversized regular file. The [chain and diamond test](../component/test_modules.py) also exercises a 33-file graph with a leaf larger than 64 KiB. For current composition and size rules, use [S-MODULE-023](../../spec/SPEC.md#s-module-023). The [earlier guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/modules/README.md#source-file-availability) records the reader fix and the pinned installation that preceded it.

## Replay reference and native behavior

The [base cases](cases.json) cover 36 inputs. The [authored client](fixtures/observe.vive) checks the raw input against each entry's domain. It reads the stored tag and returns it with the payload. The expected tag is 0 for `Ok` and 1 for `Err`. For an invalid input or failed conversion, Reference reports `err`. The original [C observer](observer.c) calls that outcome `trap` and checks that neither output was written.

The runner compares the original literal expectations with Reference and with native C at O0, O2 and under ASan/UBSan. It also checks eight [current lookup failures](lookup.json) and a private dependency edit. Three [historical refusals](rejections.json) have changed. The [component suite](../component/test_modules.py) exercises a cycle with resolved declarations, an import after a domain and a public function that returns a private nominal value. A client can pass the value to another public function without being able to name its type.

Use a clean checkout and a system C compiler with sanitizer runtimes. Build the tools at the revision you report.

```sh
./dev build vive surfaceCompiler nativeC referenceCases
work=$(mktemp -d)
python3 surface/tests/modules/replay.py --cc gcc \
  --core-tools-built-from "$(git rev-parse HEAD)" \
  --artifacts "$work/modules" --report "$work/modules.json"
```

The [runner](replay.py) checks the tracked tree before and after the replay. A successful run exits with zero and sets `passed` to `true` in the JSON. On failure, inspect `error` and the stage's captured output. Add `--edited` and select fresh paths to run the six [edited cases](edited-cases.json). The editor replaces the body of `run` with `return u.bump(u.N(0))?` and rejects an earlier revision after the dependency changes.

The same runner accepts `--corpus lexical` for [calls and constructors with the same name](lexical/README.md) or `--corpus outcomes` for [variants across modules](outcomes/README.md). It executes two roots for each corpus and checks that an admitted dependency edit changes the selected outcome.

## Inspect retained results

The initial corpus was frozen at `b5cb22cf`. See the [draft sources and replay at 909abda2](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules) for the braced functions and the earlier inline and shared emission strategies. The [first replay](../../../docs/spec/results/surface-modules.json) used Surface `4f458f95` and Core tools from `9afe4767`. The [post-fix replay](../../../docs/spec/results/surface-modules-current.json) used revision `9a2dd5ea`. The [edit replay](../../../docs/spec/results/surface-module-edits.json) used separately frozen edited inputs. Run `python3 -m unittest surface.tests.retained_evidence.test_module_evidence` to check these saved reports against their original cases and controls. [Historical module experiment](../../authoring/modules/README.md)
