# Surface cross-layer runners

Use these runners when a change needs to be visible in a running program. The two scalar runners share source cases and independently specified answers. Their inputs enter the program at different points. [Corpus and expectations](../oracles.py)

| Runner | Where the input enters | What the test reads |
| --- | --- | --- |
| Standalone | Surface binds a row’s inputs while emitting a Core program. | Core Reference and two separately compiled executables publish a value or take the error exit. |
| Callable | Surface emits a worker for each entry. The reference tool and a Rust caller supply each row at runtime. | The worker returns a success flag and writes a result on success. The caller checks that refusal preserves its output slot. |

The [original scalar cases](../oracles.py) use `trap` for any calculation that has no value. For the 22 inputs outside a declared domain, the typed loader must refuse the input and identify the range. Both reports count these as `input_refusals`. The standalone runner must leave no generated program or map. The Rust caller still passes these words to the native entry and checks that it returns false. For the other 369 rows both routes execute the worker. A failed checked operation must take the error exit.

Run from the repository root with Python 3.11+, the pinned Core Lake on `PATH` and a system C compiler. With a standalone Lean distribution, append its `bin` directory to `PATH` so the native builds use the system compiler and headers. The commands below use `python3` explicitly. [Toolchain setup](../../../core/README.md#try-it) · [Surface test selection](../../TESTING.md)

## Standalone programs

```sh
make test-surface-core PYTHON=python3
```

The scalar runner feeds the emitted file to `vive check-exe`, executes it with `vive run --observe`, emits C with `nativeC --observe` and links the Core runtime at `-O0` and `-O2`. Each route must match the oracle. The runner also tests the public CLI, edits the sum program and deliberately widens a checked conversion in generated Core. Make prints the location of `report.json`, then runs the stored-variant check against a real provider. That second check builds shared libraries with Clang by default and checks an opaque ticket and a B-tree replacement at both optimization levels. Set `CC` to choose the C compiler for both checks. [Scalar runner](integration.py) · [Variant runner](../libraries/variant-results/check.py)

To keep the per-case Core, C and executables for inspection, run the scalar script directly. `--artifacts` creates a new directory. Use `--lake /path/to/lake` to select the pinned Lake executable.

```sh
./dev build
run_dir=$(mktemp -d)
python3 surface/tests/cross_layer/integration.py --report "$run_dir/report.json" --artifacts "$run_dir/cases"
```

Read `status` and `stage` in the report. If a case failed, `failed_case` identifies the source entry, inputs and expected answer. Inspect its generated files in the case directory. For a failure during setup or the mutation controls, start with `error`. The report also records the base revision and tool versions. [Recorded scalar qualification](../../../docs/spec/results/surface-scalar.json)

## Callable exports

```sh
make test-surface-exports PYTHON=python3
```

This target needs `cc`, `ar` and `rustc`. The runner copies Core’s runtime headers into `headers/`, compiles each emitted C worker against them, archives the objects and links a Rust test caller. It checks the scalar corpus and two zero-argument entries, including a checked overflow. Boolean inputs use the C and Rust boolean types. The default is `--opt 2`. Make prints a temporary directory containing `run/results.json` and `run/logs/`. Read the first failed command’s stderr for a tool failure, or compare the two observations for the failing case against `cases.json`. [Export runner](exports.py) · [Recorded export qualification](../../../docs/spec/results/surface-exports.json)

`--opt` chooses `0`, `2` or `s` for the C worker. This command saves the report at `$run_dir/O0/results.json`.

```sh
./dev build
run_dir=$(mktemp -d)
python3 surface/tests/cross_layer/exports.py --opt 0 --artifacts "$run_dir/O0"
```

## Checked edits

Use the edit replay when changing one-body edits or their lowering. It changes an increment from `n + 1` to `n + 2` in a helper that the caller invokes twice. It checks the stale retry and observes values and traps before and after the edit through both call strategies, Core Reference and native `-O0`/`-O2`. [Editor guide](../../EDITING.md) · [Replay](../edit_integration.py)

```sh
./dev build
run_dir=$(mktemp -d)
python3 surface/tests/edit_integration.py --report "$run_dir/report.json" --artifacts "$run_dir/edits"
```

## Reference tapes

When replaying many rows against the same loaded program, call `prepareHostEntry` once per procedure and use `prepared.runObserved` for each row. Preparation checks the procedure and its public schema. Each call binds its own inputs, external memory, fuel and allocation policy. The span observer shows how to interleave procedures while keeping prepared entries local to that program. The AV1 comparison measures how much time preparation took in one recorded replay. [Span observer](../libraries/word-spans/SpanReference.lean) · [AV1 measurements](../algorithms/av1-sized-header/README.md#reference-receiver-cost)
