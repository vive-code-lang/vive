# Buffered writer: pending data is a responsibility

This bounded RP-01 control uses existing Source/Core owner transitions, with no
compiler or Core permission change. The [eight logical histories](CASES.json)
and [separate wire oracle](WIRE.json) qualify at `c56e4e0ab`: 16 scripted Reference
and 32 real-file pointer-native observations across inline/shared and O0/O2.
Runner and supervisor exit 0. Of 107 commands, 100 succeed, two deliberately
refuse missing foreign authority (exit 1), and five refuse invalid Source custody
or types (exit 2). [Qualification](QUALIFIED.json).

```mermaid
stateDiagram-v2
    [*] --> Clean: open
    Clean --> Dirty: queue
    Dirty --> Dirty: refuse before write
    Dirty --> Clean: transfer both bytes
    Dirty --> [*]: explicit discard
    Clean --> [*]: close
```

A refused flush retains the same Dirty owner and both pending bytes; retry is an
explicit Source policy. Dirty discard closes without flushing. Terminal error
zero still consumes the owner. A modeled trap discards pending data once and
publishes no ordinary output. Source keeps every original error cause explicit.
The private Report is encoded through a scalar entry; this selects no native
compound ABI.

The native observer reads actual complete file bytes, queue/state snapshots,
handle identity, discard data and chronological events. Writer syscalls and
observer reads have separate counters. Reference observes only public scores and
custody, never native file contents. Two admitted semantic faults keep the same
public scores: one discards instead of writing, and one corrupts a retained queue.
The independent data/event observations detect both. Five Source neighbors reject
abandonment, copying, wrong-nominal close and retry after either consumed close
outcome. Missing foreign authority also refuses in both modes.

The first receiver passed eight scripted rows, then failed C compilation because
a forced header hid the later POSIX feature macro. The corrected command defines
it before all headers; the failed receipt and unchanged oracles remain retained.

## Reproduce

With the existing Core tools and pinned Lake available:

```sh
python3 surface/tests/resources/buffered-writer/check.py \
  --revision HEAD --output /tmp/vive-writer-replay \
  --lake /absolute/path/to/pinned/lake
```

Use a fresh output directory. The receiver guards HEAD, maintained inputs, tools
and the compiled Lean imports, and retires its own six ELF products after use
(163,840 allocated bytes). It does not rebuild tools. The original eight-case raw evidence, including the failed first receiver, is
privately retained: [retention summary](../../../../docs/research/results/buffered-writer-linux.json).
Restore with `python3 scripts/artifacts.py restore buffered-writer-linux --from release`;
fresh download, exact inventory, isolated restore and optimized saved inspection
all exit 0. Later acquisition additions remain separate.

## Boundaries

Refusal is injected **before write**. Terminal error is injected **after actual
close**. Real short/zero/error writes or actual close failures are fatal unsupported
adapter observations, never relabeled ordinary refusal. Clean means application
queue empty, not fsync durability. The initial eight histories do not activate acquisition/queue refusal; the
separate [four-case additive gate](acquisition/README.md) now qualifies the
Open/Queue/QueueClose ordinary outcomes, with no Source-program changes.
The separately [qualified prefix control](prefix/README.md) now preserves a
known one-byte suffix with the same Source policy. This is an explicit requested
prefix, not arbitrary kernel short-write handling. Unknown progress, arbitrary
buffering, cancellation, crash recovery, SDK, native refinement and performance
remain unqualified.
[Contract and next cases](CONTRACT.md) · [Cross-layer progress research](../../../../docs/research/write-progress-and-terminal-custody.md).
