# Checked Core word calls

This is an experimental bridge contract, frozen before implementation. A
bodyless private Surface declaration supplies explicit scalar domains:

```vive
probe(n:Input) -> Result[Value,Error];
```

`--core-library FILE` selects a checked Core library. The declaration binds an
identically named public Core procedure. Surface input names must match the
live Core word formals; argument order in the Surface signature may differ from
Core's formal order. Each input must remain present on both ordinary exits.
Every type must be a plain word without a loan or generic parameter. The initial
bridge requires `Result[A,E]` and refuses public or inferred prototype signatures.

Exactly one initially vacant word must be produced on success and exactly one
on error. These may be the same word. Ambiguous or unaccounted formals reject;
there is no guessing from names such as `result` or `error`. The checker reads
Core's public declaration query; it does not repeat Core's custody analysis.

Arguments are evaluated left to right and copied, so Core cannot mutate Surface
locals through those word arguments. Returned payloads are checked against the
selected Surface domain on **both** ordinary exits. Core success becomes `Ok`;
ordinary refusal becomes `Err`, including zero. Existing Surface traps remain
private failure. Core Fault retains Core's separate unwinding path; ordinary
occupancy facts do not prove a procedure fault-free.

Only callable typed-storage emission is admitted initially. Standalone System
emission, resource or borrowed arguments, multi-payload library outputs and
implicit foreign authorization are outside this bridge. Final linked Core still
requires public admission; native foreign leaves retain their declaring-module
grant requirement. A successful query alone never grants execution authority.

Every compiler invocation queries the selected source afresh. Generated Core
imports that source and therefore remains dependent on it; the query is **not an
immutable build snapshot**. Regenerate and recheck after a dependency change.
Changed-provider and collision controls must accompany the behavior replay.

The independent matrix contains 176 callable inputs: explicit domain failures,
shared payload slots, differently ordered inputs, repeated calls, loop reuse and
mutated Core inputs that must not change the caller's value. The fixture and
oracle do not establish automatic cleanup or an agent-token efficiency win.
