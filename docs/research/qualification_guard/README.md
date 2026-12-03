# Run the N07 guard study

The N07 guard checks whether the files selected for a run are still the ones the controller inspected. This study varies two things independently. It places 289 optional evidence files inside or outside the checkout, and it compares rereading the selected executable and build record with checking their metadata between full reads. The guard is timed on its own. The retained compiler executable is input data for the guard.

To **inspect the original measurements**, follow the [saved-results reader](../results/n07-guard-comparison/README.md#replay-scope). It recomputes the statistics for both hosts without running the controller. To **collect new measurements**, follow the [frozen comparison](../n07-guard-comparison.md) using the disposable worktree below. The controls deliberately edit files there.

## Select the original inputs

Start at the repository root in a full clone that contains the study’s Git history. You’ll need Python 3, `/usr/bin/git`, `tar`, authenticated `gh` for the [evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05), and a native time utility (GNU time on Linux or `/usr/bin/time` on macOS). Run these blocks in order in the same shell. Keep the location of `$work` for inspection.

```sh
work=$(mktemp -d)
producer=80e823ddefce1503fdd08ce86512c66424a52fa6
revision=3ae44d4918dee64307a43a38901c15157ba6cef5
mkdir "$work/healthy" "$work/runner"
git worktree add --detach "$work/checkout" "$producer"
git archive "$revision:docs/research/qualification_guard" | tar -x -C "$work/runner"

healthy=surface-scoped-origin-n07-healthy-20261107.tar.gz
sealed=surface-sealed-query-20261106.tar.gz
gh release download evidence-2026-11-05 --repo vive-code-lang/vive --dir "$work" \
  --pattern "$healthy" --pattern "$sealed" --pattern research.tar.gz
tar -xzf "$work/$healthy" -C "$work/healthy"
member=docs/research/results/surface-custody-context/sealed-query/normal/inputs/declarations.elf
tar -xOf "$work/$sealed" "$member" > "$work/declarations.elf"
```

The producer revision supplies the controller and its checkout. The runner revision supplies the four Python files for this comparison. Preparation needs the entire producer tree, the [83 saved N07 files](../../artifacts/inventories/scoped-origin-n07-healthy-20261107.json), the original ELF and the intact `research.tar.gz` archive. It reconstructs the 43-member source bundle and checks its selection. If your main checkout is sparse, materialize the disposable tree with `git -C "$work/checkout" sparse-checkout disable`.

## Run the controls before sampling

Use `control` for a new host. The original Linux producer used CPython 3.12.7 through `/usr/sbin/python3`. For a producer replay, set `runtime=producer` and `python=/usr/sbin/python3` in the block below. The runner checks the original interpreter image and alias. Use a single writer per checkout and state directory.

```sh
runtime=control
python=python3
runner="$work/runner/run.py"
state="$work/state"
"$python" -I -S -B "$runner" prepare --checkout "$work/checkout" \
  --state "$state" --evidence "$work/healthy" --elf "$work/declarations.elf" \
  --receipts "$work/research.tar.gz" --runtime "$runtime"
"$python" -I -S -B "$runner" controls "$state"
```

Preparation creates `$state`. Inspect `controls.json` against the [mutation table](../n07-guard-comparison.md#mutations-frozen-before-timing), including the write through a shared mapping. The two modes can give different verdicts when file contents change and metadata stays identical. Use a fresh workspace for a new run so any failed controls remain available to diagnose.

```sh
"$python" -I -S -B "$runner" measure "$state" --revision "$revision"
"$python" -I -S -B docs/research/results/n07-guard-comparison/summarize.py "$state"
```

`measure` uses `/usr/bin/time` by default. Pass `--meter PATH` if GNU time is installed elsewhere. Each of the 24 blocks covers all four combinations. Each child performs one warm and one timed call. The [summary reader](../results/n07-guard-comparison/summarize.py) checks the sample order and meter records, then prints JSON with `samples` equal to `96`, the host and revision identities, cell medians, quartiles and paired differences.

## Interpret and retain the run

`guard_ms` covers the guard’s Git calls, file checks and report save. Enrollment and the final byte check have separate clocks. Peak RSS covers the lifetime of the child process. The reader converts Darwin’s byte count and GNU time’s KiB count to MiB. The observation files also report paths and logical bytes read, including repeat reads of the same file. For an untimed Linux trace of the runtime, Git and snapshot file accesses, run the following command before retiring the checkout.

```sh
strace -f -qq -e trace=%file -o "$state/snapshot-files.trace" \
  "$python" -I -S -B "$runner" worker "$state" snapshot
```

Retain `inputs.json`, `initially-absent.json`, `controls.json` and `measurement/` from `$state`. Review local paths before sharing a trace and follow the [evidence storage guide](../../artifacts/README.md). Once the saved summary is readable from its retained location, remove the worktree with `git worktree remove "$work/checkout"` and retire the temporary copies in `$work`.
