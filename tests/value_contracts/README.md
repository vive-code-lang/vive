# Read-policy contract controls

This S1 corpus freezes prospective observations before its finite model. It
imports neither compiler and selects no Vive default. The programs below are
fixture instructions, not proposed Surface or Core syntax. [Research context](../../docs/research/value-use-and-call-transport.md)

The initial caller record A contains inline word 7 and a link to caller-owned
cell A containing 100. Unrelated record B contains word 19; cell B contains 200.
All objects live through the call and result observation, but not forever.

Compare three explicitly different contracts:

| Policy | Parameter meaning | Identity | Stability interval |
| --- | --- | --- | --- |
| `snapshot` | Fresh shallow copy of A at `bind`; links keep their pointees | Distinct from caller A | Snapshot inline fields persist; pointee writes remain observable |
| `place` | Observe caller A | Same as caller A | No mutation freeze |
| `stable-shallow` | Observe caller A | Same as caller A | No external write to A's inline word or link from `bind` through `return`, including later arguments |

`stable-shallow` deliberately does not freeze pointees or unrelated objects.
All parameters are read-only through the parameter itself. External writers are
declared fixture effects, not implicitly authorized callbacks in today's Vive.
A rejected program has no execution or effects: this is a static contract
comparison, not a runtime-refusal trace. Replacing a policy with another is a
semantic change, not a transport optimization.

The instructions have these exact meanings:

- `bind`, then `call`, then `return` delimit argument capture and callee execution.
  A `later-argument` write occurs between binding and call; a `callback` write
  occurs inside the callee. `before` and `after` writes lie outside the interval.
- `read inline` reads the parameter's copied or original word; `read pointee`
  follows its current link. `same-place` compares parameter identity with A.
- `scratch` materializes a call-local address containing the parameter's inline
  word and reads it back. It never promises original caller identity.
- `escape TARGET result` declares a loan observed after return but before the
  caller ends. `param` points into the parameter record, `pointee` into the
  linked cell, and `scratch` into call-local scratch. A snapshot record and
  scratch expire at return; a linked cell does not. No target can escape to a
  `global` destination that outlives the caller.
- A returned loan carries place-observation permission after return, without
  extending the parameter's stability promise. `read-loan` observes that place.
  This is an explicit fixture policy, not a selected future returned-borrow API.

The literal answers in `cases.json` include admission/reason, exact tagged
observations, ordered external writes and final caller state. Shared answer and
state names only factor identical expectations. They are not computed from the
program or either compiler. The corpus is informed by the completed research,
not a blinded holdout. Its 15 programs and 45 policy comparisons do not cover
general aliases, atomics, concurrency, pinning, duties, native code or inference.

The literal corpus was committed at `cb4c9c6ac` before `model.py`. The separate
model passes 45 comparisons (32 admitted, 13 rejected) and distinguishes eleven
targeted implementation faults. These faults are counterexamples, not eleven
complete alternative semantics. It does not import answers or either compiler.
`check.py` compares complete observations with type-sensitive JSON equality;
model crashes are failures, not successful mutation detections.

```sh
python3 -m unittest discover -s tests -p 'test_value_contracts*.py' -v
python3 tests/value_contracts/check.py --report /tmp/vive-read-contracts.json
```

Use a new report path. The CLI refuses overwrite, verifies unchanged corpus
bytes against the frozen Git commit, and records whether its model/check/test
sources are committed and clean. A development run with uncommitted sources is
explicitly marked; a source revision alone does not certify those contents.

Next: extend independent pinning and duty controls, then qualify supported
contracts through actual Source, Core and native observations before adoption.
Preserve these frozen answers; never refresh them from model output.

## Post-freeze clarifications

The frozen answers remain unchanged. In the initial-state description, “all
objects” means the initial caller-owned objects; snapshot records and scratch
expire earlier. `escape param` loans the inline word. `escape pointee` captures
the cell designated when that instruction executes; later relinking cannot
retarget the loan. `snapshot-deep-clones` deliberately changes pointee reads
only; it is not a complete deep-clone policy for returned loans.

Astra's subsequent static review accepted every frozen outcome and identified
that optimized Python could disable decisive `assert` checks in the first
uncommitted checker. A controlled `python -O` run confirmed the false pass after
erasing observations. Explicit `QualificationError` checks now replace those
assertions; the optimized-interpreter regression must reject that mutant.
Ordinary-mode observations were unaffected. This is a checker correction, not a
change to the corpus or a compiler result.

## Additive post-model controls

`holdouts.json` was frozen separately at `e97a869af`, after the baseline model
`71209276d`. Its two programs add six comparisons: a same-value write still
violates stability, and a captured pointee loan retains its original cell after
the caller relinks. These are informed post-model additions, not blinded tests
or part of the original 45. They pass five admissions and one rejection, and
detect two additional targeted faults. The report keeps both groups separate.
