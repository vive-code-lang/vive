# An anchored duty across a root read

The independent client retains `Settled@slot` while a public test helper reads
the slice length. That helper neither receives the duty nor constructs a new
one. The caller drops the returned word, then performs the original recycle and
close sequence. The unchanged settlement receiver supplies all expected words,
allocation counts and policy mutations.

This follows Core's existing LateAck/private-decoder example without granting
Surface the decoder's private issuer authority. The helper lives only in the
test provider copy. It cannot mutate backing, settle an obligation or establish
physical event quiescence.

The signature-edit holdout will add an output word on both ordinary exits.
A fresh query must expose it; the old actual map must fail, and adding the actual
without accounting for the live result must also fail. A deliberately repaired
caller binds and drops that word. A subsequent invalid provider must fail its
query. A renamed-formal control retains explicit binding by provider role rather
than coincidental local spelling. Expected outcomes are frozen in `cases.json`
before the new harness; no passing evidence is implied by this document.
