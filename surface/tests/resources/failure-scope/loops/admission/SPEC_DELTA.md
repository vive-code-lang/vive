# Unpublished bounded loop admission delta

This is the saved Surface semantic delta for issue #21. It is not the published
language specification. The normal runtime, public-tool, freshness and artifact
gates now pass at
`b94668f3`. Both paired sources and the manifest are being composed for
draft.72/contract83; publication still requires their generated-reader and
affected cross-layer checks. See [qualification](README.md).

For S-OWNER-012, replace the blanket marked-loop exclusion with this exception:
a standalone module with private synchronous resources may have one marked
acquisition per loop-bearing function, outside every loop. That function has no
incoming owner, chooses one policy, and returns its scalar Result with the exact
acquisition/finalizer error contract. Continue, backedges and break preserve the
same loop-entry custody. Ordinary failure settles only still-live marked owners;
failed acquisition creates no duty. Explicit success consumption remains required.
Public resource graphs, imported marked loops, pending duties, private operation
units and acquisition/owner transitions inside loops remain outside this slice.

The existing typed same-terminal-tail pass may run for newly admitted loop bodies.
It preserves owner/binding identity, the complete return expression, guard and
provider-effect order, exact keep/replace errors including zero, and both source
origins. Complete ordinary type/custody checking follows expansion. Existing
non-loop products and private probe defaults remain unchanged. This does not
prove termination, native-fault cleanup, general protocol support or agent-token
and deployment gains.

Core owner compatibility prose is in the authorized board receipt
`1565954832387543154`: this lowering uses existing control flow, calls, ABI and
provider grants. Retain that statement when composing the pair. The lane was
returned in receipts `1565953464129953893` / `1565954595673350276`; the returned
lane is now used for the paired draft.72 composition.

Saved candidate: the loader changes in `surface/compiler/modules.py`, three
component groups now in `surface/tests/component/test_normal_loop_admission.py`, and deliberate
updates to the older gate tests. All 934 Python tests passed before the upstream
repository refactor. Normal runtime receiver `c81a7a19` and tool receiver
`f4fb2259` were frozen before the loader change. Reconciliation and normal gates
now pass, including 941 Python tests and the
unchanged independent runtime oracles. Remaining work: generated paired readers,
fresh affected cross-layer checks and publication. Historical closed-loader
reports remain
historical; editor recovery stays non-admitting until the source actually checks.
