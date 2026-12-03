# Run FFmpeg's FATE regression suites

FATE runs FFmpeg's configured recipes against upstream references. The Vive runner gives stock and patched FFmpeg the same targets and sample directory, then compares the verdicts by target name. The comparison rule comes from each upstream recipe and can include a numerical tolerance. For file bytes, decoded frames and packet clocks, use the [paired pipeline checks](../media.md#read-the-reports).

## Start with local tests

From the Vive root, set `OUT` to the directory containing the configured `stock/` and `vive/` trees from the [paired build](../media.md#build-and-compare). The local suite uses generated fixtures.

```sh
python3 ports/ffmpeg/upstream/fate/run.py --suite local \
  --stock "$OUT/stock" --vive "$OUT/vive" --out "$OUT/fate-local"
```

The runner discovers targets from each build's Makefile. For a focused rerun, pass `--target fate-NAME` using an entry from `targets.tsv`. Repeat `--target` to select several. Supply just `--vive` or `--stock` to inspect one side. For parallel make, pass `-j JOBS`. FATE writes media and verdict files under each build, so use separate configured trees for concurrent runs.

## Add the official samples

Set `SAMPLES` to an existing FATE sample tree, or sync a reusable copy. The upstream mirror changes over time. Retain the sync details with a published run.

```sh
SAMPLES=.research-cache/ffmpeg/fate-samples
mkdir -p "$SAMPLES"
rsync -rltLW rsync://fate-suite.ffmpeg.org/fate-suite/ "$SAMPLES/"
```

```sh
python3 ports/ffmpeg/upstream/fate/run.py --suite software --samples "$SAMPLES" \
  --stock "$OUT/stock" --vive "$OUT/vive" --out "$OUT/fate-software"
```

With `--samples`, `software` includes local and sample-dependent software targets. Without it, `software` selects the local suite. Use `--suite external` with `--samples` for only the additional targets, or `--suite hardware` for FFmpeg's separately scheduled hardware targets. Each configuration determines the available catalog. [Suite selection](run.py) · [Recorded software run](../../checkpoints/2026-11-18/combined-988.md#reproduce)

## Diagnose a failure

1. Open `targets.tsv` in the report directory. It gives the target, suite and verdict per build. `not-configured` identifies an absent target, while `not-selected` identifies one outside the run.
2. Read each arm's `summary.json` for the actual make exit, selected count, missing references and build errors. A selected target counts as a pass only when FATE writes a fresh successful `.rep`. Matching failures still give a nonzero runner exit.
3. For `no-result`, inspect the arm's `make.log` for a failed prerequisite. For a test failure, inspect `tests/data/fate/<name>.err` in the configured build. Re-run the target with the original samples and keep both attempts.

Report the source revisions, build profile, host, selected suite and per-arm outcomes together. The build manifest and a component's trace or refusal test identify the checked procedures behind an observed result. [Evidence placement](../../../../docs/artifacts/README.md)
