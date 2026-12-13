# Bounded module acceptance corpus

Use the [entry fixture](fixtures/entry.vive) to test how the loader resolves declarations across files. It imports [units](fixtures/units.vive) twice, as `u` and `again`. The public functions `run` and `alias` accept the same nominal type, `units.N`. The `diamond` function reaches the same declaration through two other modules. The declaration `other.N` has its own identity even when its bounds match. [Module lookup](../../spec/SPEC.md#s-module-001) · [Composition by procedure](../../spec/SPEC.md#s-module-023)

## Check lookup and dependency edits

From the repository root after [building the compiler](../../README.md), inspect the public contract and run the focused component tests.

```sh
./surface/vive api surface/tests/modules/fixtures/entry.vive --entry run
python3 -m unittest surface.tests.component.test_modules \
  surface.tests.component.test_module_edits surface.tests.component.test_module_io
```

The API reports `n` as `units.N` and the result as `Result[units.N,units.E]`. An edit to the private `step` in `units.vive` can change `run(0)` from `Ok(1)` to `Ok(2)` without changing this API. The edit tests check the revision of the entire loaded graph so an earlier edit request becomes stale after that change. [Edit cases](edit-cases.json) · [Edit tests](../component/test_module_edits.py)

For a lookup defect, inspect the declared module name and the path relative to the entry's parent. An import of `pkg.types` expects `pkg/types.vive` declaring `module pkg.types`. Check [lexical resolution](lexical/README.md) for shadowed names, [forwarders](forwarders/README.md) for bound literals, [named outcomes](outcomes/README.md) for constructor lookup, and [resources](resources/README.md) for provider and finalizer scope.

## Source file availability

`import std.bit_count` selects the installed standard module. A quoted `import "std/bit_count.vive" as local` selects a file relative to the importer. An edit snapshot tracks both files in either import order.

The [filesystem test](../component/test_module_io.py) checks reads and later freshness checks separately in child processes. It exercises regular files, symlinks, FIFOs and directories. If a source file cannot be read, the request reports `S_IMPORT` at the import directive, or at the start of the file for the entry itself. This includes FIFO and directory inputs. A mismatched module name or conflicting import qualifier also reports `S_IMPORT`. Replacing a loaded file with a FIFO, or retargeting an import to another file with identical bytes, makes the earlier snapshot stale. A child timeout fails the test. FIFO coverage requires `os.mkfifo`.

The [original packet](io-cases.json) records a size refusal for IO09. The current test accepts the oversized regular file. The [chain and diamond test](../component/test_modules.py) also exercises a 33-file graph with a leaf larger than 64 KiB. For current composition and size rules, use [S-MODULE-023](../../spec/SPEC.md#s-module-023). The [earlier guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/modules/README.md#source-file-availability) records the reader fix and the pinned installation that preceded it.

## Replay reference and native behavior

The [base cases](cases.json) and [refusals](rejections.json) cover 36 inputs and eleven source diagnostics. The runner checks each emitted Core client under `inline` and `shared`, compares reference results with literal expectations, then runs the C [observer](observer.c) at O0, O2 and with ASan/UBSan. It separately verifies that a private dependency edit changes the returned value. Run from a clean tracked checkout, with tools built at the revision you report, the pinned Lake and a system compiler with sanitizer runtimes.

```sh
./dev build
work=$(mktemp -d)
python3 surface/tests/modules/replay.py --lake lake --cc gcc \
  --core-tools-built-from "$(git rev-parse HEAD)" \
  --artifacts "$work/modules" --report "$work/modules.json"
```

Use an absolute Lake path if needed. The [runner](replay.py) checks the tracked tree before and after the replay. An exit of zero and `passed: true` in the JSON identify a completed run. On failure, inspect `error` and the matching stage's `.stderr` in the artifact directory. For the [edited cases](edited-cases.json), add `--edited` and select fresh outputs. This path invokes `.venv/bin/python` for the editor.

## Inspect retained results

The initial corpus was frozen at `b5cb22cf`. The [first replay](../../../docs/spec/results/surface-modules.json) used Surface `4f458f95` and Core tools from `9afe4767`. The [post-fix replay](../../../docs/spec/results/surface-modules-current.json) used revision `9a2dd5ea`. The [edit replay](../../../docs/spec/results/surface-module-edits.json) used separately frozen edited inputs. Run `python3 -m unittest surface.tests.retained_evidence.test_module_evidence` to check these saved reports against their original cases and controls. [Historical module experiment](../../authoring/modules/README.md)
