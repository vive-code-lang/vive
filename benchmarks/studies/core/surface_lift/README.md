# Moving production procedures to Surface

The [initial production lift](../../../results/2026-11-16-surface-lift/README.md) compares the same physical frames before and after the source move. The [native frontend study](../../../results/2026-11-16-native-surface/README.md) profiles compilation and traces previously slower translations into their callers. Run the commands from the repository root after building the Core tools with `./dev build`. The native comparisons need Clang. Linux also needs GNU objcopy. Only the token recount needs tiktoken.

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

The archived screens include candidates that remained in Core. Restore `surface-lift-20261116` with `python3 scripts/artifacts.py restore surface-lift-20261116`. The raw reports retain individual samples, both outcomes, input counts and the original candidate patches. The checked-out Git revision supplies the landed source. `report.py` accepts repeated input files per host and compares matched cases on both machines. It accepts identical instructions or two qualifying native runs, and records any application regression attributed to a single candidate. Pass `--tokens` in an environment with tiktoken to recount landed source, including its full physical frame.

To recount the published cohorts after restoring the release, run this from the repository root with tiktoken installed. The report records wider procedures individually as well as whole-file totals.

```sh
raw=benchmarks/results/2026-11-16-surface-lift/raw
python3 benchmarks/studies/core/surface_lift/report.py --screen "$raw/m5-screen.json" "$raw/xeon-screen.json" "$raw/m5-forward.json" "$raw/xeon-forward.json" --repeat "$raw/m5-repeat.json" "$raw/xeon-repeat.json" --caller-attribution "$raw/caller-attribution.json" --tokens --output /tmp/vive-surface-lift.json
```
