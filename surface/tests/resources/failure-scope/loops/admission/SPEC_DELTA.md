# Unpublished bounded loop admission delta

This is the saved Surface semantic delta for issue #21. It is not the published
language specification. The shared generated readers/manifest have not been
changed, and the candidate must not be published as admitted until its normal
runtime, public-tool, freshness and paired-reference gates pass.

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
returned in receipts `1565953464129953893` / `1565954595673350276`; no shared
spec edits have been made in this checkout since that exchange.

Saved candidate: the loader changes in `surface/compiler/modules.py`, three
component groups in `surface/tests/test_normal_loop_admission.py`, and deliberate
updates to the older gate tests. All 934 Python tests passed before the upstream
repository refactor. Normal runtime receiver `c81a7a19` and tool receiver
`f4fb2259` were frozen before the loader change. Remaining work: reconcile latest
main's module split, rerun component/cross-layer gates, execute both policies and
emitters against unchanged independent oracles, verify stale edits/provider
changes and all refusal neighbors, compose both specs/compatibility/HTML, and
only then publish normal admission. Historical closed-loader reports remain
historical; editor recovery stays non-admitting until the source actually checks.
