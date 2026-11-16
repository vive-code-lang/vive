# Scalar binding drafts

Internal experiment: [binding_drafts.py](../binding_drafts.py) generates ordinary
existing prototype syntax from an explicitly selected provider and explicit
Source parameter/result types. It uses the real Lean parser and checked inquiry;
`recheck` computes a fresh binding in the supplied surrounding module. The saved
draft plan grants no authority.

The initial slice requires retained scalar word inputs and one word per exit.
It infers no numeric bounds, owner policy, finalizer, generic instance, effect or
capability. Missing options refuse. The caller must still use normal provider
source/closure checks for emission and actual Core/native execution.

Run the [independent component controls](../../tests/component/test_binding_drafts.py):

```sh
.venv/bin/python -m unittest surface.tests.component.test_binding_drafts
```

This is neither a public command nor new grammar. Generated prototypes and
mapping/query/recheck costs must all be counted before claiming agent savings.
See the [research and next gates](../../../docs/research/lean-surface-contract-derivation.md).
