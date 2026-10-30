# Conversion guard qualification

The candidate removes only a redundant **conversion** guard after its operand
has been fully evaluated. If the operand's declared numeric domain is `[a,b]`
and the target is `[c,d]`, containment `c <= a` and `b <= d` implies the target
check succeeds for every already-valid operand. The conversion still snapshots
the value and preserves source evaluation order. Nominal types remain distinct.

This is conditional on the existing emitter invariant: a successful numeric
expression satisfies its declared domain. Entry checks, Core provider result
checks, every arithmetic intermediate and narrowing conversions must establish
that invariant before their value is used. A declaration about a raw provider
word is not proof that the returned word is valid. The optimization does not
cache facts about mutable locals, infer bounds from branch predicates, or widen
an intermediate expression to match its eventual result type.

`cases.json` froze 29 literal observations at `e1bb6ae1`, before the change.
The public receiver exercises both call strategies through Core admission,
Reference, native O0/O2 and fatal ASan/UBSan, including untouched output sentinels
on traps. The mandatory companion runs are the unchanged normal failure-scope
matrices, covering actual provider successes/refusals, malformed outputs,
consumed owners and modeled-trap finalization. None is a proof of general native
correctness or asynchronous resource completion.

```sh
.venv/bin/python surface/tests/conversions/check.py \
  --artifacts /tmp/vive-conversions --core-tools-built-from HEAD
```

Build `vive` and `nativeC` from the same Core source first. Reports retain actual
command outcomes and emitted/native sizes. Per-command elapsed time includes
startup and is an observation, not a controlled speed benchmark. Instrumented
fixture executables do not measure complete application deployment size.
