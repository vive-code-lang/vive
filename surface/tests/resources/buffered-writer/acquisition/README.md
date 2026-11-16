# Acquisition and queue refusal

The four additions frozen at `1816b106b` qualify at `c3f0afac4`, with the Source
program unchanged. Their Open/Queue/QueueClose ordinary outcomes now execute in
Reference and real-file native controls. [Qualification](QUALIFIED.json).

The combined gate repeats the original eight histories plus these four:
24 Reference / 48 pointer-native observations, five reused Source refusals and
two reused same-score faults. Of 147 commands, 140 exit 0, two deliberate missing
grants exit 1 and five Source refusals exit 2. Runner/supervisor exits are 0.
The four additions account for eight Reference and sixteen native observations;
call modes and O0/O2 repeat the same histories.

Open Err0/Err63 creates no owner or file. The observer performs no file IO and
reports an explicit Absent state; handle zero is a sentinel, not an identity.
Queue Err7/Err0 retains the same Clean W17 owner and empty queue. Source closes
it exactly once and preserves queue and terminal error causes independently.
The acquired empty file is actually reopened/read by the observer. A new flag
distinguishes that observation from no file existing after failed acquisition.

```sh
python3 surface/tests/resources/buffered-writer/check.py --acquisition \
  --revision HEAD --output /tmp/vive-writer-acquisition-replay \
  --lake /absolute/path/to/pinned/lake
```

Raw evidence is privately retained: [retention summary](../../../../../docs/research/results/buffered-writer-acquisition-linux.json).
Restore with `python3 scripts/artifacts.py restore buffered-writer-acquisition-linux --from release`;
fresh download, exact inventory, isolated restore and optimized saved inspection
all exit 0. Six owned ELF products were retired (188,416 allocated bytes).
These are bounded scripted acquisition/queue errors, not actual OS failure injection. The initial
eight logical/wire packets remain immutable. Known write-prefix progress has its
own [prospective packet](../prefix/CONTRACT.md); no such permission or result
follows from this qualification.
