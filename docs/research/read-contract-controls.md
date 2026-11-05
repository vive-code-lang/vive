# Read, identity and capture controls

The [joint value-use study](value-use-and-call-transport.md) leaves new read
defaults open. This first bounded S1 slice turns that uncertainty into literal
observations that a future design must address. It compares three explicitly
different policies, rather than calling a change of meaning an optimization.

The [corpus and reproduction guide](../../tests/value_contracts/README.md)
freezes 15 programs and 45 comparisons at `cb4c9c6ac`, before the separate finite
model. It records exact admission/reasons, typed values, ordered writes and
caller state. The model matches all 45 and detects eleven deliberately wrong
implementations; nine regression groups include malformed fixtures, model
crashes, optimized-interpreter checks and report overwrite refusal.
These are finite model results, not new Vive syntax, compiler admission,
inference, native safety or physical no-copy guarantees.

## The distinctions the controls preserve

| Case family | Snapshot | Place observation | Shallow-stable observation |
| --- | --- | --- | --- |
| Callback changes caller's inline word | Read the captured word | Read the new word | Reject the write during the declared interval |
| Later argument changes that word | Capture precedes the later argument | Observe the changed word in the callee | Stability already began at binding |
| Callback changes the shared pointee | Observe the pointee change | Observe the pointee change | Observe the pointee change: only inline fields are frozen |
| Callback changes the link itself | Keep the captured link | Follow the new link | Reject the link change |
| Compare parameter identity with caller A | Distinct | Same | Same |
| Take and use a call-local scratch address | Admit | Admit | Admit |
| Return a loan into the parameter record | Reject: copied record expires | Admit within caller lifetime | Admit under an explicit subsequent place-observation contract |
| Return the linked cell's loan | Admit within cell lifetime | Admit within cell lifetime | Admit within cell lifetime |
| Retain scratch or a caller-owned object beyond its lifetime | Reject | Reject | Reject |

The returned-loan fixture deliberately does not extend the argument's stability
promise. That is one explicit control policy, not a chosen future borrow API.
External writers have declared effects in these fixtures; an implemented
language must justify its actual capabilities and alias rules. A rejected
program never executes, so its expected write trace is empty. This is distinct
from runtime refusal after partial effects.

These cases explain why a single type-wide “escapable” flag is insufficient.
Materializing a local address, comparing original caller identity, returning an
inline-record loan and returning a linked-cell loan impose different constraints.
An address in one body also does not by itself require a pointer-shaped callable
entry: an implementation may materialize local storage under the chosen contract.
This model does not establish that a particular backend performs that lowering.

## What a stronger implementation must demonstrate

The eleven targeted faults cover changing snapshots into place reads, deep-cloning
their shared cells, starting stability too late, freezing too much or too long,
forgetting link/identity requirements, permitting expired/global captures and
rejecting every result loan. Every detection includes a concrete mismatching
case and policy. The checker propagates tool failures; a crash cannot stand in
for a semantic counterexample. It also distinguishes Boolean identity from the
integer one, which Python's ordinary equality would conflate. The faults are
partial implementation errors, not complete definitions of eleven other policies.

An independent Astra static review accepted all frozen outcomes and caught an
optimized-Python checker weakness. Root reproduced a false pass with assertions
disabled and observations erased. Explicit checked exceptions and a real
`python -O` regression now prevent that pass. The literal corpus is unchanged;
the earlier ordinary-mode comparison remains a finite development observation.

Two later controls were frozen at `e97a869af` after baseline model `71209276d`.
Their six comparisons preserve a no-write interval even for a same-value write,
and preserve the captured cell when a returned loan's original record is later
relinked. They add five admissions, one rejection and two targeted fault
witnesses. The report separates these informed post-model additions from the
original 45; they are not blinded holdouts.

The [qualification summary](results/value-contracts/summary.json) links the
tested Git source, Python versions and scope. Complete compressed receipts for
[ordinary Python](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/value-contracts/normal.json.gz) and
[optimized Python](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/value-contracts/optimized.json.gz) retain every
observation and fault witness. Both runs match and their listed model/check/test
sources were committed and clean. This does not certify unrelated working files.

This slice establishes no winning default. It has no generic inference, arbitrary
alias graphs, atomics, concurrent schedules, pinning, linear duties or resource
adapter. It runs neither Surface nor Core nor a native compiler. Pinning and
duty histories, existing SSH and other RP profiles, actual full-flow tests and
the failure-inclusive whole-agent study remain separate obligations in
[Surface's plan](../../surface/PLAN.md) and the
[Core companion](../../core/design/value-transport-plan.md). Both language specs
remain compatible because the corpus changes no admitted program or ABI.
