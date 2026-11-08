# Inspecting saved owned-join evidence

The four-call normal gate completed at `9b3d24229`. This reader checks its retained
bytes without importing archived Source, calling Git, reopening the historical
query/owner or running a worker. The producing run and saved inspection are
separate evidence.

## Evidence layout and boundaries

The reader checks 53 critical regular files: seven frozen manuals, 34 original
run files, eight copied post-state inputs, empty parent streams and the Root
selection/review. It closes the manual/run/case subtrees. The full release
inventory separately covers all curated source, notices and check receipts.
Original labels and absolute paths remain byte-identical inside receipts; the
reader maps copies through the explicit evidence root.

The manual supplies three exact complete worker frames, all eight complete typed
host snapshots, exact request/stdin images and both LF post states. Full ordinary
replies are retained and byte-bound; only their pre-frozen selected invariants
are an oracle. Historical inode records and transitions are checked as data.
Copied inodes are never claimed to equal the original observations.

## Commands

Restore the independently downloaded and verified release payload:

```sh
python3 scripts/artifacts.py restore custody-owned-joins --from release
.venv/bin/python -I -S -B surface/tests/context/custody-owned-join/check_saved.py \
  --evidence .research-cache/evidence/pattern-in-scope/custody-owned-joins-20261108
```

Repeat with `-O` for saved-data validation. To run the six independent corruption
cases against an existing evidence root, use an absent artifacts directory:

```sh
.venv/bin/python -I -S -B surface/tests/context/custody-owned-join/check_saved_controls.py \
  --evidence .research-cache/evidence/pattern-in-scope/custody-owned-joins-20261108 \
  --artifacts /tmp/vive-owned-join-saved-controls
```

That driver checks an intact neighbor in each Python mode, changes only its own
trial copies, retains exact diagnostics and removes completed trial copies.
[EXPECTATIONS.md](saved-controls/EXPECTATIONS.md) preserves the six groups frozen
before reader implementation; its original unrun wording records that stage.

## Observed checks

The reviewed reader passes both modes on the curated payload. All six negative
cases per mode refuse: worker tail, host-interface tampering, sibling stdin
request, missing LF post state, extra unused-body facts file and changed report
guards. Worker/host/stdin/report mutations refuse at immutable byte binding;
those tests do not separately reach later semantic comparison branches. LF and
extra-file controls reach their post-state and closed-membership checks. The
maintained driver also passes all twelve trials with no target replay.

All 136 release members passed downloaded byte/mode comparison, standard restore
and restored saved inspection in both modes. The archive is 990,637 bytes, holding
3,305,140 raw bytes. Read [summary.json](summary.json) for its exact digest and
[private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05).
No original run or case input was retired. None of these checks grants public
custody authority, current freshness, edit permission, optimized joined-flow,
client Core/native behavior, nested cancellation or complete agent-cost savings.
