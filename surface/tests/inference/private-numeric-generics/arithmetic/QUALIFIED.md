# Closed numeric-template arithmetic

The [independent packet](CONTRACT.md) freezes twelve literal histories before
execution: six successful publications and six traps. A manually authored
concrete-helper treatment has the same six public contracts as the templates.

At `b17c89a2ff75ba78494b95e95515fe5bbdea7408`, tools
`2512ebb27234f0275d9a13f6ee4121093a6e0f4b`, packet
`45fe991059aada00e8372e356da8401a3a50eedf`, the [receiver](runtime.py) passes:

- 244 commands, all exit zero, including two complete Source checks and two exact
  public wire-API comparisons;
- 24 admitted generated Core cells in inline/shared modes;
- 48 Reference observations: 24 successes and 24 traps;
- 96 native observations: 48 successes and 48 traps, using GCC O0/O2;
- actual arity-one/two C prototypes, complete words, raw output and two canaries.

These observations repeat twelve histories across two treatments, call modes
and optimization levels; they are not 144 independent histories. Count and Byte
boundary increments succeed, then their next values trap. Full-word MAX is
published exactly from MAX-1; MAX+1 traps. Subtraction underflows, while MAX-MAX
successfully publishes zero. Earlier Count failure survives multiplication by
zero and explicit widening outside the helper. Every input fits its public
contract, so entry guards cannot account for these arithmetic failures.

False returns leave the initialized MAX-1 sentinel untouched. Successful zero
returns true and publishes zero. Large words are exact decimal transports;
expected arithmetic is never recomputed from the tested compiler.

All 48 owned executables were removed and are absent: 754176 logical and 786432
allocated bytes. [Verified private Release evidence and restore inventory](../../../../../docs/research/results/private-template-arithmetic-linux-20261117.json)
retain raw receipts, generated Core/C, exact input tapes and frozen literals.
Restore group `private-template-arithmetic-linux-20261117` and use its saved reader
for offline inspection without rerunning targets. Existing S-INFER-003 and unsigned arithmetic rules suffice; no source
syntax, semantics, Core instruction, ABI or compiler implementation changed.
There is no callback-order, lifecycle, package, performance, native theorem,
whole-agent token result or fresh full-suite claim from this finite matrix.
