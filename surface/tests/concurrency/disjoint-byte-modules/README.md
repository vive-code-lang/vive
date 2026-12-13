# Imported mutable workers and parent reuse

[partition.vive](partition.vive) splits the input between two calls to
[paint](paint.vive). After both workers finish successfully, the parent
copies the first byte of a nonempty right partition to the start of the
input. Worker mode 1 writes a byte and returns a rejection code as data.
Mode 2 checks a narrower range after each write. If this check fails,
the parent skips the copy and refuses. Writes on either side survive.

From the repository root, run the example and replay the
[original cases](CASES.json).

```sh
./vive run surface/tests/concurrency/disjoint-byte-modules/partition.vive \
  --entry run --inputs '["hex:0a141e28323c",2,17,33,0,1]'
python3 surface/tests/concurrency/disjoint-byte-modules/replay.py
```

The example returns `[0,10219]` with bytes `[33,17,33,40,50,60]`.
The [replay](replay.py) checks eight Reference calls. On Linux it
also runs the [C observer](host.c) at O0 and O2, including a ninth case
where the thread launch fails before either worker starts. It checks
caller output sentinels, byte canaries and starts, returns and joins.
The [schedule check](../../../../proofs/lean/checks/HostConfluence.lean)
covers success, the mode 1 rejection and the mode 2 refusal on a modeled
machine.

## Original qualification

The [reuse record](REUSE.json) links the eight earlier task contexts
and the native launch denial. Two expected byte sequences changed when
the parent began copying a byte after the join. The
[original packet](QUALIFIED.md) records the revisions and observations
for [source.vive](source.vive) and [worker.vive](worker.vive).
