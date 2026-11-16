# Known progress keeps only the suffix

The four histories frozen at `f3e620676` qualify at `7b5ad55b2`, with the Source
program unchanged. The provider actually requests and receives count1, retains
only the remaining byte in Dirty, then follows the existing explicit retry or
discard policy. Discard cannot undo the prefix already written.
[Qualification](QUALIFIED.json).

The combined run repeats original8 + acquisition4 + these four prefix histories:
32 public Reference / 64 pointer-native observations. The prefix cohort accounts
for eight public Reference / sixteen native observations. Eight additional
model-private state observations reuse the same four contexts; they are not new
histories and observe no physical file. Of 200 commands, 193 exit 0, two expected
missing grants exit 1, and five reused Source refusals exit 2. Runner/supervisor
exit 0.

The native observer records actual write request bytes/counts, queue snapshots,
whole sink, discarded suffix, identity and ordered events. A duplicated-prefix
fault produced `[12,12,201]` instead of `[12,201]` while keeping the public report.
The observer detects it. The earlier two same-score faults are also replayed.
A separate symbolic fault preserves the old head instead of the suffix: its
public score still matches, but the private Core state probe detects it.

```sh
python3 surface/tests/resources/buffered-writer/check.py --prefix \
  --revision HEAD --output /tmp/vive-writer-prefix-replay \
  --lake /absolute/path/to/pinned/lake
```

Source `flush(take Dirty)` already returns one selected owner per ordinary exit;
retained ownership never promised unchanged contents. No Source/Core rule, ABI
or permission changed. Scripted state inspection stays within the model's defining
Core module and grants no public Source/native projection.

These are deliberately requested one-byte writes followed by an adapter stop
signal, **not** OS errno or evidence of a two-byte kernel request returning short.
Unknown progress, arbitrary buffering, fsync/durability, async completion and
native refinement remain outside the gate. Seven owned ELF products retired
(217,088 allocated bytes); raw evidence is privately retained in the
[retention summary](../../../../../docs/research/results/buffered-writer-prefix-linux.json).
Restore with `python3 scripts/artifacts.py restore buffered-writer-prefix-linux --from release`;
fresh download, exact inventory, isolated restore and optimized saved inspection
all exit 0. Keep original8, acquisition4 and prefix4 cohorts separately attributed.
No performance/token claim follows.
