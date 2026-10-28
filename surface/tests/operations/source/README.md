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
