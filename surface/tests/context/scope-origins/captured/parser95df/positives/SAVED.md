# Saved inspection of the eight positive workers

`check_saved.py` imports only the Python standard library. It reconstructs all
eight complete replies and request bytes from the pinned seven-file manual,
then checks the retained producer report, raw streams and fourteen case files.
It does not import or rerun a controller, reader, consumer, Source compiler,
worker, query or native target.

```sh
python3 -B surface/tests/context/scope-origins/captured/parser95df/positives/check_saved.py --original
python3 -B -O surface/tests/context/scope-origins/captured/parser95df/positives/check_saved.py --evidence PAYLOAD_ROOT
```

The closed receipt is revision `ae390f11f628b4d1bd6e902f6191ccd8c78ee85a`:
eight actors in the frozen order, twenty-one ordered guards, sixteen
worker-reported query observations, no failures, and a null independent inner
process count. The eight canonical stdout frames total 73,166 bytes. Both
recorded case states have exactly nine directories and fourteen regular files.

`--original` reads the fixed original paths and also compares current file and
case-node identities/modes with the historical report. `--evidence` reads:

```text
inputs/positives/{MANIFEST.json and its seven named payloads}
run/report.json
run/workers/00/{stdout.bin,stderr.bin} ... 07/{stdout.bin,stderr.bin}
case/m0/{sources,providers,requests}/...
case/m1/{sources,providers,requests}/...
root-prelaunch.json
parent.stdout
parent.stderr
```

The copied case files may be mode 0644. Evidence mode checks their exact bytes
and regular-file membership, without treating copied modes, timestamps or inodes
as original. The original twenty-three-node states and thirty file records stay
verbatim historical data. Only case/stream filesystem paths are mapped; raw W
paths, labels and facts are never normalized.

The selected audit covers forty-two critical files and closes the manual, run
and case subtrees. Additional curated source/history/runtime/review files outside
those subtrees are the archive inventory's separate responsibility. Original
manual directories also contain maintained scripts and documentation, which are
outside the eight pinned data objects.

All 185 selected release files (843,420 raw bytes) were downloaded and compared
byte for byte with modes, standard-restored and inspected in both Python modes.
The [summary](summary.json) records the producing revision and archive digest;
the [inventory](../../../../../../../docs/artifacts/inventories/parser95df-positives-20261108.json)
records every saved member. Restore only the selected evidence group:

```sh
python3 scripts/artifacts.py restore parser95df-positives --from release
python3 -B surface/tests/context/scope-origins/captured/parser95df/positives/check_saved.py \
  --evidence .research-cache/evidence/pattern-in-scope/parser95df-positives-20261108
```

Report/prelaunch byte pins identify this retained run; the independent manual
still supplies every expected fact. Empty parent streams and the Root prelaunch
record are saved evidence, not independent kernel-exit or runtime authentication.
Saved inspection grants no current freshness, execution/edit authority, new
Core/native behavior, public custody API or agent-cost result. It never repairs
or restores missing evidence automatically.
