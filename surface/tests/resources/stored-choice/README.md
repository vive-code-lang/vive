# Stored-owner contract corpus

This is a prospective S1/S5 behavior corpus, frozen before its independent model
or Surface syntax. It does not admit stored owning alternatives in Surface.
Read the [cross-layer study](../../../../docs/research/stored-resource-outcomes.md)
for Core's library, separate inline prototype and their evidence boundaries.

`cases.json` describes abstract logical owners, not Linux descriptor numbers.
A leaf carries a nominal type, a unique identity and an inert observed word.
`LateAck` denotes a mandatory anchored duty, never a disposable decoded receipt.
A choice carries its declared type, selected arm and exact payload. Checkpoints
observe the complete live frame, settled identities, carrier allocation requests
and the last ordinary result. They are authored expectations, never generated
from the interpreter or emitted Core under test.

The `library` profile reserves one carrier allocation and treats a hidden choice
as mandatory. It refuses anchored generic payloads. The `inline-model` profile
reserves no carrier allocation, requires every hidden arm's roots, and permits
fault disposal only if every arm has a legal disposer. These are intentionally
different contracts. An inline allocation denial cannot simulate an allocation
that the representation does not request.

Operations are a fixture language, not a proposed Vive spelling. `put` moves one
payload; `take` consumes a choice; `settle` explicitly discharges a leaf;
`leave` models transfer to a scope with specified available roots; `call` tests
ordinary refusal or a potentially faulting child. Invalid actions must refuse
before changing the state. Constructor refusal retains its input. Child faults
settle the child's live heap before the caller's admitted live heap.

The independent `model.py` now passes 12 histories, 27 literal checkpoints and
13 rejection neighbors without reading any `expected` object. Nine incorrect
policies are detected, including input consumption on refusal, duplicate moves,
changed payloads, active-arm-only scope/disposal and reversed fault unwind.
Run `.venv/bin/python -m unittest surface.tests.test_stored_choice_model` from
the repository root. Fixture acquisition is test setup authority; it grants no
production constructor or physical event authentication.

Next connect a separately implemented ordinary Core control. Public Surface lowering and physical resource adapters remain
pending. No unit-only result can substitute for that integration gate. Count
complete source, provider work and retrieval when comparing future syntax.


## Ordinary Core native control

The [six frozen physical cases](native-cases.json) project the library histories
onto the original Core file/socket client. `core_control.py` queries its actual
checked declarations through both engines, then exercises Clang O0, O2 and fatal
ASan/UBSan. At `bbe75b8d`, all 18 ordinary observations pass. Eighteen calls to an
admitted same-type wrong-value variant retain custody and allocation behavior;
twelve successful paths expose its wrong result while refusal sentinels survive.
The [retained receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/stored-choice-native.json)
and [fresh replay](../../../../docs/research/results/stored-choice-reconciled.json)
keep the old and new compiler pins. Matching `fd5d77fb` tools reproduce every
command and observation after D61/D62 and incoming custody/backend changes.

```sh
.venv/bin/python surface/tests/resources/stored-choice/core_control.py \
  --artifacts .local/stored-choice-native --lake /path/to/lake \
  --core-tools-built-from HEAD
```

This checks the ordinary Core client with real Linux descriptors. The full 27
model checkpoints, inline alternatives, Reference execution and a Surface storage
connector still need separately qualified receivers. No timing was measured.
