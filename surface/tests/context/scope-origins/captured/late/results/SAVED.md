# Inspect the sixteen saved worker results

The original cohort passes at `4144369567d86bcba933e85335b396d59c3e9bf8`:
eight healthy and eight intended fault replies, with no first failure. The actual
266,246-byte report is independently selected by blob
`6cd3030cbece9e7158473c4f664e0b6b35d5353b`.

[check_saved.py](check_saved.py) compares all sixteen complete wires directly with
the frozen primary manual replies. It checks all twenty input objects, immutable
requests/argv, 37 ordered guards, the 70-node filesystem history, 36 initial
regular files and 32 retained streams. Original live inspection passes normally
and under optimized Python. Source review corrected a list/count bookkeeping
error before the checker ran; producer records and manual expectations did not
change.

```sh
python3 -I -S -B surface/tests/context/scope-origins/captured/late/results/check_saved.py \
  --run "$PWD/.local/object-model-research/late-origin-workers-01" \
  --sources "$PWD" \
  --parent-stdout /tmp/vive-late-origin-workers-20261108-01.stdout \
  --parent-stderr /tmp/vive-late-origin-workers-20261108-01.stderr --live
```

Relocated inspection requires explicit `--case-copies` and `--aliases` inputs;
it never falls back to original paths or claims copied inode identities. The
[completed retention summary](summary.json) records all 128 release
members downloaded and standard-restored. Root's original and restored saved
inspections pass in both Python modes. Original roots, files and streams remain
intact. To inspect the restored files:

```sh
python3 scripts/artifacts.py restore late-origin-workers --from release
base="$PWD/.research-cache/evidence/pattern-in-scope/late-origin-workers-20261108"
python3 -I -S -B surface/tests/context/scope-origins/captured/late/results/check_saved.py \
  --run "$base/run" --sources "$base/inputs" \
  --parent-stdout "$base/parent/stdout.bin" --parent-stderr "$base/parent/stderr.bin" \
  --case-copies "$base/case-copies" --aliases "$base/aliases.json"
```

The reader executes no retained language, worker, receiver, recipe, controller or
process-helper code. It checks saved consistency and current files, not execution
authentication. Sixteen queries are healthy-worker reports; 32 inner attempts
remain source predictions and the independent count is null. N09/N10 have source
reach and paired refusal evidence, without independent in-memory telemetry.
No native proof, public custody/edit authority, language/specification change or
whole-agent cost result follows.
