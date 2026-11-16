# Selected call boundary for the first consuming variant slice

Frozen before compiler edits. This supplements the six manual histories without
changing them or claiming execution. It does not choose a general default.

The provider has one live opaque Dirty input, consumed on both ordinary Core
exits, and one vacant sealed WriteState output, present only on Core success.
No loan/anchor/paired dependency or extra owner input is admitted in this slice.
Scalar inputs, if present, are exact-name retained words; Source passes distinct
snapshots. The Source prototype must explicitly mark the owner input `take` and
match its exact nominal origin. All three payload alternatives are private and
bound to the checked Core declaration.

On Core success, destructive selection introduces only the active payload owner.
A stored owning carrier is noncopy; moving it transfers the cleanup obligation.
On ordinary Core refusal the provider has already settled the input, exposes no
variant, and the Source call takes its modeled trap continuation **outside** the
consumed owner. It must not invoke that owner's terminal again. No application
Err0 is manufactured. This error edge needs its own provider/refusal qualification;
the six manual actions all return a variant and do not test it.

Before the call begins, argument evaluation and narrowing failures still see the
input owner live and run its applicable trap finalizer. After the call, selected
payload guards see the selected returned owner, not the consumed Dirty. Exact
cleanup order, sibling owner duties and failure output sentinels remain checked.
This slice adds no caller-visible owning ABI, asynchronous access, normal-exit
implicit settlement or permission to discard successfully.
