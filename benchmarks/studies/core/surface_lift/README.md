# Moving production procedures to Surface

The lift study asks whether rewriting a procedure body in Surface changes its public result, the state it leaves in its caller, or the cost of compiling and executing the caller. It compares two bodies with the same physical frame under **one** compiler. To compare **two compiler revisions** on the same source, use the [frontend cutover study](../surface_frontend_cutover/README.md).

## Measure the cost of field access

A full traversal reads each field once. Run the same generated input at
both revisions to compare field lookup. The plain and generic records
specialize to the same sequence of `u32` fields.

```sh
(cd core && lake build vive nativeC surfaceFrontendClock)
work=$(mktemp -d)
python3 benchmarks/studies/core/surface_lift/scaling.py --records --sizes 4 16 64 256 \
  --work "$work/rows" --output "$work/times.json"
```

All samples are in milliseconds. `frontend` times parsing and lowering
with the files already loaded. `check` and `native_export` each start
a fresh compiler process. None of these clocks times the compiled program.

With `--records call`, each size is the number of word inputs to a
callee that adds the first and last. One caller passes sibling fields of
a record. The other edits a field of a separate pair, then passes
independent slots. Both run the [place overlap checks](../../../../core/Vive/Core/Check/PlaceState.lean).
The [operand resolver](../../../../core/Vive/Core/Check/PlaceOperands.lean)
binds all siblings when it opens the first field.

```sh
work=$(mktemp -d)
python3 benchmarks/studies/core/surface_lift/scaling.py --records call --sizes 8 64 512 \
  --work "$work/rows" --output "$work/calls.json"
```

`check.siblings` and `check.roots` give elapsed milliseconds for fresh
`vive check` processes. The runner warms up each file once and alternates
their order. Compare each caller across builds because their frames differ.

## Measure joins in the checker

These Core procedures XOR the integers from 1 through the smaller of
the input and the branch count. In `diamonds`, each branch initializes a
different local on only one path. A revised frame can make the checker
revisit later joins. In `ladder`, the frame has two slots and each branch
can enter a different point in one shared suffix. This exposes the cost
of ordering pending arrivals even when their slot states agree.
In `dispatch`, each loop iteration selects one arm, writes a local
unique to that arm, and rejoins before advancing the cursor. This
exposes repeated traversal of the loop as slot states change.
In `guards`, every local is initialized before the first branch. Each
branch can jump to the same return. Updating the XOR result leaves the slot
states unchanged, so these arrivals share one wide frame.

```sh
work=$(mktemp -d)
for shape in diamonds ladder dispatch guards; do
  python3 benchmarks/studies/core/surface_lift/scaling.py --flow "$shape" \
    --work "$work" --output "$work/$shape.json"
done
```

Only `core/.lake/build/bin/vive` is needed. Use `--compiler PATH` to
compare another build on the same files. Each row gives the number of arms
and slots and the elapsed milliseconds for fresh `vive check`
processes after one warmup, including startup and parsing. Use `--sizes`
to vary the branch count, for instance `--sizes 1024 2048 4096` for the
ladder. Compare each shape across builds because their frame widths differ.

## Measure lender lookup

A record reference lends a field to the named result `held`. The procedure
reads and drops that loan repeatedly, then returns a final loan. The two
files differ only in whether the lender is the first or last input.
The [checker](../../../../core/Vive/Core/Check/LoanNames.lean) shares a
name index when resolving declared origins at entry, transfers and returns.
With `--loans nested`, two intermediate references lead from the lender
to the record containing the field. The [loan search](../../../../core/Vive/Core/Loans/Search.lean)
can follow those exact projections without indexing every slot.
With `--loans guarded`, the procedure checks each word input with
`?` before issuing one loan. Each possible refusal checks the same
result declaration, even while the result slot is vacant.

```sh
work=$(mktemp -d)
python3 benchmarks/studies/core/surface_lift/scaling.py --loans \
  --sizes 64 256 1024 --work "$work" --output "$work/loans.json"
```

Each row reports the input count and the number of projections into `held`. `check.first` and
`check.last` are elapsed milliseconds for fresh `vive check` processes.
After one warmup of each file, the runner alternates their order.

With `--loans joined`, each size is a count of record references. An
extra input selects one of them. Each branch lends its record's field to
the same local, which the procedure reads after the branches meet.
`check.forward` and `check.reverse` time branches in ascending and
descending lender order. The [loan join](../../../../core/Vive/Core/Loans/Parents.lean)
keeps each possible parent once in slot order.

## Pick a source pair

The original [Core baseline](https://github.com/vive-code-lang/vive/tree/2d03dfdce94e42611aa15a46066918e850d6ec19) and [authored Surface checkout](https://github.com/vive-code-lang/vive/tree/a7b4ca09c06273d3737f395df4454a6d0c299414) contain the matched files. The [candidate selector](qualify.py) searches for framed `surface {` or `surface ->` bodies and looks up the original procedure by file and name. It requires identical frame declarations. Run the original screen from its authored checkout with the baseline available in Git. For a whole-corpus screen using the current checkout, first run `./benchmarks/bench inputs ffmpeg defradb` at the repository root. The selector reads Core files from the language Git index and application files from their [pinned source indexes](../../../README.md#fetch-application-inputs). An explicit historical `--authored` uses the files present in that Git revision. For another matched pair, use `--base REV` and limit `--paths` to the affected files. Check the selected procedures in the report before interpreting the timings.

| Question | Measurement |
| --- | --- |
| Are the results and writes the same at both success and refusal? | `qualify.py` observes arguments through a generated caller and compares native text. |
| Do the public callers still behave the same? | `consumers.py` builds the reachable callers, then `caller_runtime.py` times the changed ones using those products. |
| Does the source move affect build time? | `compile.py` measures fresh export, Clang and package builds. `applications.py` measures the corresponding application exports. |
| How does checking scale with procedure count or body size? | `scaling.py` varies the number of procedures. `--body-only` varies the operations in one body. |
| What do the original screens show? | [Restore the archived observations](#recount-the-published-cohorts) and feed the matched files to `report.py`. |

## Run the observers

The [initial production lift](../../../results/2026-11-16-surface-lift/README.md) compares the same physical frames before and after the source move. The [native frontend study](../../../results/2026-11-16-native-surface/README.md) profiles compilation and traces previously slower translations into their callers. For the native frontend commands below, start at the root of the [measured compiler checkout](https://github.com/vive-code-lang/vive/tree/f1fbf06bffc354795010c95ec83bb134c0f40e7b) and build its Core tools with `./dev build`. The [original lift driver](https://github.com/vive-code-lang/vive/blob/a7b4ca09c06273d3737f395df4454a6d0c299414/benchmarks/studies/core/surface_lift/README.md) describes the earlier Python frontend. The native comparisons need Clang. Linux also needs GNU objcopy. Only the token recount needs tiktoken.

```sh
(cd core && lake build surfaceFrontendClock)
study=benchmarks/studies/core/surface_lift
work=$(mktemp -d)
python3 "$study/qualify.py" --work "$work/native" --output "$work/native.json"
python3 "$study/consumers.py" --work "$work/callers" --output "$work/callers.json"
python3 "$study/caller_runtime.py" --work "$work/callers" --callers "$work/callers.json" --output "$work/caller-times.json"
python3 "$study/compile.py" --work "$work/compile" --output "$work/compile.json"
python3 "$study/scaling.py" --work "$work/scaling" --output "$work/scaling.json"
python3 "$study/scaling.py" --body-only --work "$work/inner" --output "$work/inner.json"
python3 "$study/applications.py" --work "$work/apps" --output "$work/app-compile.json"
```

`qualify.py --paths file.vive ...` narrows the run. It exports fresh results directly. A small Core caller exposes a retained result in the native ABI. A separate observer records every scalar argument on success and refusal, including writes the plain C entry would hide. The buffer tapes include real signatures, truncated inputs and endian boundaries. The worker directories retain generated C, object files and the runner for inspection. For a changed executable, `--repeat-built proc1,proc2` reuses the linked images and both input tapes.

`consumers.py` finds public word-result callers in changed files and in direct importers. It compiles each root with its whole import graph, including other private helpers. `caller_runtime.py` runs changed roots through the emitted C signatures and compares their results and writable buffers. An external provider requires its normal host adapter and may be absent from this standalone study.

`compile.py` times checked loading, complete C export of the fresh-result roots, separate Clang compilation, a cold package build, a no-op build and a one-helper edit. Its independent-body cohort keeps the real body text while qualifying local procedure names. Pass `--authored a7b4ca09c` to freeze the original 108 bodies for a compiler comparison. `applications.py` times export of selected unchanged applications with their authored dependencies. `scaling.py` varies procedure count in a single file and in four-procedure imported files. The native frontend clock reads the graph once, then times parsing and lowering in process for both Core and Surface, consuming the located instruction lines. The end-to-end commands also include process startup, file loading and Core admission. The earlier Python study timed the physical-body lowerer inside a warmed interpreter.

## Recount the published cohorts

The archived screens include candidates that remained in Core. Restore `surface-lift-20261116` with `python3 scripts/artifacts.py restore surface-lift-20261116`. The raw reports retain individual samples, both outcomes, input counts and the original candidate patches. The checked-out Git revision supplies the landed source. `report.py` accepts repeated input files per host and compares matched cases on both machines. It accepts identical instructions or two qualifying native runs, and records any application regression attributed to a single candidate. Pass `--tokens` in an environment with tiktoken to recount landed source, including its full physical frame.

To recount the published cohorts after restoring the release, run this from the repository root with tiktoken installed. The report records wider procedures individually as well as whole-file totals.

```sh
raw=benchmarks/results/2026-11-16-surface-lift/raw
python3 benchmarks/studies/core/surface_lift/report.py --screen "$raw/m5-screen.json" "$raw/xeon-screen.json" "$raw/m5-forward.json" "$raw/xeon-forward.json" --repeat "$raw/m5-repeat.json" "$raw/xeon-repeat.json" --caller-attribution "$raw/caller-attribution.json" --tokens --output /tmp/vive-surface-lift.json
```
