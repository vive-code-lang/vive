# Differential compiler tests

Run this suite when a change could affect the result of a checked word operation, the bytes written through a mutable view or the exit taken after a provider call. The [generated corpus](check.py) compares each observation against an independent Python model.

From the repository root, install the [Core toolchain](../../../README.md#try-it), Python 3.11+ and a C compiler, then run the suite.

```sh
./dev check differential
```

The suite builds its tools and runs linked calls, portable SHA, the generated corpus and the read-only and writable foreign-view fixtures. `make test-core-differential` selects the same clients. Set `CC` to choose a compiler. On success the corpus prints the input count and one observation count for each of the three execution paths.

For a change to linked calls, select the [admission checks](../linked_calls/admission.py), [private banks](../linked_calls/banks.py), [C exports](../linked_calls/exports.py) or [FIFO services](../linked_calls/services.py) by path. For example, `./dev check differential --match linked_calls/banks.py` exercises allocation denial, launch refusal, mutual tail calls and owner receipts. The same clients are part of `./dev check calls`.

Run `./dev check differential --match portable_sha/check.py` to compare [portable SHA-1 and SHA-256](../portable_sha/contexts.vive) with Reference at `-O2` and `-Os`. The [client](../portable_sha/check.py) checks 48 compression inputs and eight stream updates for each of three variants. It compares the entire writable context on success and refusal, verifies that input bytes and native guard bytes stay unchanged, and requires the two modified stream loops to produce distinct observations from each other and the original.

## Read the three results

| Stage in a failure report | What runs |
| --- | --- |
| `reference` | The [Reference driver](../ReferenceCases.lean) admits each generated program once and calls the ordinary [Vive provider](put.vive) through the same [host-call interface](../../../Vive/Compiler/HostCall.lean) as `vive run`. |
| `native` | A C export of the caller and the same Vive provider, compiled at `-O3`. |
| `foreign` | The same caller with a [scoped C declaration](foreign.vive) and [C implementation](driver.c). Only the declaring module receives a foreign grant. |

For each input the model predicts the exit, result and entire mutable region. For example, the first program with input byte `08`, one step and seed 5 computes `8 ^ 5 = 13`. The provider stores `0d` and then refuses because its low four bits equal 13. All three paths must report refusal with the updated byte still visible. The native caller must also preserve its output sentinel. This case tests the concrete provider’s contract.

## Vary the corpus

Each generated loop reads a byte and branches between arithmetic sequences, mixing checked and wrapping operations. Programs alternate between whole views and subwindows. The first two use fixed operator sequences. Subsequent programs draw operators and operands from a random state determined by the seed and program number. Every program gets boundary inputs plus `--cases` random inputs.

After building the tools, run the corpus directly from the root with the pinned `lake` on `PATH`. The first command generates a larger reproducible corpus. The second instruments both compiled paths and requires a C compiler with the matching AddressSanitizer and UndefinedBehaviorSanitizer runtimes.

```sh
python3 core/tests/integration/differential/check.py --seed 19 --programs 16 --cases 256
python3 core/tests/integration/differential/check.py --cc gcc --sanitize address,undefined
```

## Reproduce a failure

On the first failure, the runner exits unsuccessfully and prints the directory it kept. Successful runs remove their temporary products.

1. For a disagreement, read `failure.json` for the stage, case index, inputs, expected observation and actual observation. For a failed subprocess, read `stdout`, `stderr` and the last line of `commands.txt`.
2. Keep `run.vive`, `put.vive` and `cases.json` together. Replay copies them into fresh scratch and uses the saved expectations. Replace the path below with the printed directory and repeat any compiler or sanitizer flags from the failing run.

```sh
python3 core/tests/integration/differential/check.py --replay /path/to/saved-program
```

For an ordinary provider mismatch, pass the inputs and expectation to `vive opt probe --save-case` and use the [optimizer reducer](../../../tools/optimizer.md). For a failure confined to the foreign path, retain the selected C provider, generated header and compiler command with the reproducer.
