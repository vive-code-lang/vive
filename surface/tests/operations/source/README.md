# Operation source neighbors

These paired Core programs define concrete admission obligations for the next
Surface connector. They are source controls, not implemented Surface syntax or
a native asynchronous adapter. Read the [reviewed boundary](../../../../docs/research/operation-source-boundary.md)
and the independent [operation histories](../../../../docs/research/operation-contracts.md).

Each case first admits its complete positive program, then changes only the
listed source fragments and requires rejection at the intended instruction.
The actual published owned-read library remains unmodified. Thirteen pairs cover:

- Retaining a late-ack obligation while releasing returned backing; a decoded
  receipt is independently disposable.
- Returning both the original ready token and backing on submission refusal,
  and preventing reuse of the ready token after a successful move.
- Keeping target receipts and operations on the same exact view, including two
  empty views of one backing allocation.
- Preserving completion's separate backing and late-ack roles, receipt kind,
  phase identity and receipt consumption on refusal.
- Transferring a pending obligation rather than faulting or disposing of it;
  a late acknowledgement is not a settled identity.
- Keeping borrowed parameters live and private issuers inaccessible to clients.

`disposal.vive` retains the Core team's two reviewed positive examples.
`siblings.vive.inc` adapts Core's existing empty-sibling control. Only that
test appends to the provider module to invoke its private scripted issuers.
Every other client imports the provider as an outsider. This distinction is
essential: the test issuer's authority is not granted to Surface source.

```sh
python3 surface/tests/operations/source/check.py \
  --artifacts /tmp/vive-operation-source \
  --core-tools-built-from FULL_REVISION
```

Build Core's `vive` executable from the stated revision first. The report saves
both actual checker outputs, source and tool pins, and any unfinished fixture
edits. Local copies and logs remain in the artifact directory. A failed run is
retained there; it is not a successful or free rerun.

These checks establish accepted/rejected source neighbors only. They do not
execute receipts, prove device quiescence, observe allocation identity or measure
tokens. The existing Core native histories and independent S1 corpus retain
their own evidence. A Surface implementation must preserve these obligations
and separately pass full-flow behavior checks; it cannot inherit those results
just by reproducing their declarations.

Frozen source `974e10d0` passes all thirteen pairs with Core tools `1fc8bfde`.
The [retained record](../../../../docs/spec/results/surface-operation-source.json)
contains all 26 checker invocations. Two earlier draft runs remain private; the
first exposed an imprecise negative fixture whose exit still required the value
it explicitly dropped. The frozen misuse instead declares that attempted loss
and rejects the non-disposable duty at the drop itself. No compiler or oracle
was weakened to admit it.

## Internal call plans

`compiler/operation_calls.py` now projects closed public operation declarations
with one retained `slice<word>` root. It preserves exact closed nominal types,
formal order and both complete exit sets. A bound plan uses lexical slot identity:
two views with equal names or ranges do not become interchangeable. Refusal
restores exactly the declared inputs, including submission's ready token and
backing; consumed receipts stay consumed. Unrelated caller duties remain live.

`roles.json` transcribes the earlier Core-reviewed eleven-row custody table.
The query check compares it against actual compiled declarations, then exercises
both ordinary exit projections. Separate unit examples reject wrong anchors,
swapped roles, phase/kind substitutions, stale inputs, occupied outputs and
attempts to advance custody with an invented fault/cancellation edge.

```sh
.venv/bin/python surface/tests/operations/source/check_plans.py \
  --lake /path/to/pinned/lake --core-tools-built-from FULL_REVISION \
  --artifacts /tmp/vive-operation-plans
.venv/bin/python -m unittest discover -s surface/tests -p test_operation_calls.py
```

The original D47 projection supplied no finalizer, event authority, constructor
grant, fault effect or host representation. In particular, `resource: false`
does not make a duty disposable. The later D50/C49
[private terminal connector](../retire/README.md) now connects its bounded
one-view/one-duty subset to checked Surface source and emission. Its independent
frozen controls and native evidence are separate from these thirteen source pairs.

The next [split completion candidate](../split/README.md) returns backing and a
late-ack duty on success, or the original read on refusal. Its Surface product
and owning Result remain unimplemented. No early completion, automatic wait or
cancellation cleanup is introduced.

`compiler/operation_literals.py` now specializes retained Core-word inputs
without choosing a Surface spelling. It creates fresh private scratch slots,
preserves all remaining roles and exact anchors, then drops only those scalar
locals after either ordinary call exit. Binding a resource, output-only role,
nonretained scalar, unknown name or inexact/out-of-word literal rejects. The
internal full-word bound does not widen Surface's numeric domain profile.

The public-query replay additionally checks four specializations: submission
with `allow:1`, and the three target handlers with `value:0`. Both complete live
sets must still match the independently recorded role table. This remains a
contract plan: no new source, emission, closure or host connector is admitted.
