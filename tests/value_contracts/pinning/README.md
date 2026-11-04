# Place stability and moving handles

This independent S1 profile is prospective test machinery, not Vive syntax or
an implemented pinning API. It fixes logical objects, storage places and explicit
handles separately. It chooses no nominal-versus-state pinning default.

Each object owns one word. A pin token preserves the exact object's storage
place until explicitly unpinned. A scoped shared loan additionally prevents
writing, relocating or destroying its referent. A loan may depend on a named
pin token; unpinning that token requires releasing those dependent loans first.
Unrelated objects remain independent. A pin alone does not freeze the word.

`move-handle` explicitly transfers a handle between local slots without moving
its storage. This is permitted even with pins/loans because this fixture's loan
origins designate the object, not its handle slot. Current Core can impose
stricter owner-slot rules; this profile does not broaden its admission.
`relocate` moves storage and therefore requires no pin or loan. Destruction
requires no live access. A dropped loan releases only that loan.

Two objects can both contain 7. Equal payloads do not make their identities,
places or pin tokens interchangeable. `observe` returns the exact triple
`[object, place, word]`; it never returns a native address.

`cases.json` freezes twelve histories before their model. Every step has a
literal expected admission, reason, observation and complete state. State rows
are factored under `shapes`, in the fixed order `handles, storage, pins, loans`:

| Column | Row fields |
| --- | --- |
| handles | slot, object |
| storage | object, place, word |
| pins | token, object, place |
| loans | loan, object, place, optional pin token |

All rows are sorted by their first field. A refused operation preserves the
entire state and has no observation. Invalid fixture opcodes/shapes are tool
errors; they are not successful negative cases. Histories initialize one or
two objects at `p0`/`p1`; each contains 7 and has handle `a`/`b`.

The instructions and reasons are fixture vocabulary only. These informed
controls are not blinded holdouts, compiler evidence, an inference algorithm,
an OS adapter, a native no-copy promise or a proof of soundness. Actual Source,
Core and native support must be qualified separately before adopting contracts.

The first finite model matches all 78 checkpoints and detects eleven targeted
implementation faults. Four regression groups cover exact observations, model
crashes, malformed fixtures and optimized-Python qualification. Its constructor
imports no answer data. The first source freeze is `7cbbb0caf`.

```sh
python3 -m unittest discover -s tests -p 'test_pinning_contracts.py' -v
python3 tests/value_contracts/pinning/check.py --report /tmp/vive-pinning.json
```

Use a new report path. The CLI verifies frozen Git data, keeps report creation
exclusive, and reports whether its listed sources are committed and clean.
Independent static review accepted the original observations but identified
missing loan-only destruction, already-borrowed handle transfer and independent
loan/unpin cases. Add those separately before claiming that coverage.

Post-freeze clarifications: handle transfer does not relocate the referenced
object's storage. `live-access` means any live pin or loan on that object.
Explicit unpinning before destruction is this fixture's chosen protocol.
A loan with no named pin dependency permits unpinning while the loan itself
continues to prevent relocation, writes and destruction. Multiple simultaneous
pin tokens for one object remain outside the reported coverage.

The three informed post-model additions were frozen at `b25405cec` after the
baseline model `e1a46765e`. Their nineteen checkpoints now pass and distinguish
three additional targeted faults. The report keeps the original 78 and later
19 separate. These are not blinded or preimplementation baseline observations.
