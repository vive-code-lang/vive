# Inspect the four healthy N07 records

The actual run at `80e823ddefce1503fdd08ce86512c66424a52fa6` completed A/B in normal and optimized Python. All four complete replies match the independent manual values frozen before execution. Each worker reports two successful queries; eight snapshot invocations and eight child attempts are source predictions, with no independent inner-process count.

Restore the immutable [release asset](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05) and inspect saved bytes:

```sh
python3 scripts/artifacts.py restore scoped-origin-n07-healthy --from release
cache="$PWD/.research-cache/evidence/pattern-in-scope/scoped-origin-n07-healthy-20261107"
python3 -I -S -B surface/tests/context/scope-origins/captured/n07/healthy/check_saved.py \
  --run "$cache/run" --case-files "$cache/case-files" \
  --manual "$cache/manual" --reader "$cache/source/reader.py" \
  --selection "$cache/source/execution-selection.json" \
  --alias-records "$cache/aliases.json" --output /tmp/vive-n07-saved-normal.json
```

The output path must be fresh. Add `-O` and choose a second output to inspect optimized Python. The inspector executes only the exact frozen pure reader, and prohibits target imports, subprocesses, signals and network calls. It checks the report, four complete replies, twenty reported regular files, thirteen recorded guards, seventeen input provenance associations and two historical alias records. Root independently verified all 83 restored members against the maintained inventory, including file modes and hashes.

The original-view checks additionally observed the original case's current identities and symlink targets. Restored-view checks compare historical alias data: they cannot recreate historical identities or independently authenticate producer guard claims. Neither view replays a worker, declaration query or native program.

The archive preserves the first pure-control failure and three prelaunch controller drafts. The first saved inspector also failed because its JSON comparator was given a Python set; the corrected reader uses sorted JSON lists. That consumer-only error did not change the producer, independent expectations or successful worker receipts.

The timed A-to-B retarget, late source/module/model controls, public context/editor authority, whole-agent cost gate and production compiler guarantees remain open. Current Core115 build/scalar evidence is separate from this historical declarations installation.
