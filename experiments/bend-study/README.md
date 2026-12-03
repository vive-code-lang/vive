# Pinned Bend 2 probes

These eight programs test what survives compilation in Bend 2. Passing an
erased equality proof produces the same C as returning `42` directly. An
unbalanced `Array` passes the checker and evaluates to `[1, 2, 3]` in the
interpreter, then exits with status 1 in both generated runtimes. The source
study explains what these outcomes mean for Vive. [Cases and expected outputs](cases.json) · [Source study](../../docs/research/bend-2-source-study.md)

## Check the saved run

From the Vive repository root, run the offline tests with Python 3.

```sh
python3 -m unittest discover -s experiments/bend-study -p test_evidence.py
```

The two tests check the saved commands and results against the cases and
verify that the validator catches changes such as a missing refusal or an
incorrect runtime exit status. [Saved report](../../docs/research/results/bend-2-probes.json) · [Validator](evidence.py)

## Run the probes again

On Linux, install Git, Python 3, Node 24, `clang-18` and GNU binutils
(`size` and `readelf`). The saved run used Node 24.21.0 and Clang 18.1.8 on
x86-64. Start at the Vive repository root with `experiments/bend-study/`
clean. The runner records the Vive commit and requires a clean Bend checkout
at the pinned commit.

```sh
bend_run=$(mktemp -d)
git init --quiet "$bend_run/bend"
git -C "$bend_run/bend" fetch --depth 1 https://github.com/bendlang/bend.git \
  9d514f3bb0d77524fcaa652645c902e4524eb838
git -C "$bend_run/bend" checkout --detach FETCH_HEAD
python3 experiments/bend-study/check.py \
  --checkout "$bend_run/bend" --artifacts "$bend_run/results"
```

Expect three checker refusals, five JavaScript runs and ten native runs. The
runner checks that each `Array` execution fails as expected. Open
`$bend_run/results/report.json` for each command, exit status and diagnostic.
The case directories contain the inputs and any emitted source and binaries.
To repeat with the same checkout, give `--artifacts` a fresh directory name.
Discard the scratch directory after inspection or follow the [evidence storage guide](../../docs/artifacts/README.md) to retain a new run.

## Interpret the report

Node imports the Bend checker and compiler directly. Each accepted program
runs as JavaScript and as native code built with `-O3` and with `-Oz` plus
section garbage collection and stripping. The native runs use one CPU worker
with the GPU disabled. The Bun CLI proof gate and Lean `--verdict` kernel
require separate checks. [Bend adapter](probe.mjs) · [Runner](check.py)

The binary sizes describe individual dynamically linked executables. The C
control gives the executable size for a program whose only task is printing
`42`. Each duration covers a single phase or command and helps diagnose a
slow step.
