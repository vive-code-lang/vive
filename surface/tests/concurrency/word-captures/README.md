# Incoming readonly Words task captures

This packet selects one normal explicit incoming `view input:Words`
root, scalar indices and the existing one-child/foreground/immediate-await shape.
The private reader returns `Value(input[index])`; parent policy is
`2*foreground+background+Value(Small(guard))`. Domains are Index0..63,
Value0..2047, Small0..2 and Launch0. The finite implementation and runtime gate are recorded in [STATUS](STATUS.md).

Eight fresh whole-word contexts reuse the byte-worker policy reasoning, not its
literal values: Ok1700, same-index Ok1800, empty/foreground/child bounds traps,
full uint64 element refinement failure, joined parent2400 overflow and tail Small3
failure after valid1700. All host word arrays and canaries are expected unchanged.
The full unsigned maximum is stored as an exact decimal string in JSON; readers
must normalize it exactly to uint64, never float, signed word or byte.

Both native-only EAGAIN controls return Launch0. One uses valid wide values; the
other uses a valid span containing the full uint64 maximum that would fail the
helper's Value guard. Refusal precedes that guard: no prelaunch bulk element scan
or narrowing is allowed. This does not establish actual helper/read counts.

The Core route requires two stages: open two readonly whole-root child spans,
ordinary-call a dispatcher with two distinct incoming spans, then close the
children after joined dispatch. No same-span duplication or direct local-span
parallel exception is granted. Backing stays valid and unmodified through join;
scalar captures remain fresh even for equal index values.

Four semantic selectors reject a task window, edit Words, a readonly root store
and a declared-effectful reader, without guessed diagnostic codes. Stored views,
owners, host/provider calls and new typed-view rights stay excluded. Existing
numeric-domain Words shadow controls must remain ordinary scalar programs.

The gate passed 16 Reference / 40 total native observations: 32 ordinary
and eight EAGAIN across two modes and two ABIs. These are repeated observations,
not new histories. Native full backing/canaries need actual host observation;
existing SpanReference does not observe word backing after-state and must not
fake it by echoing input. The original packet was authored without target execution; no performance/token gain, general concurrency or theorem follows.
