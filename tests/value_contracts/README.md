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

Next: implement a separate finite reference model and require each deliberately
wrong policy to produce a concrete semantic mismatch. Preserve the frozen
answers; expand contracts deliberately rather than refreshing them from output.
