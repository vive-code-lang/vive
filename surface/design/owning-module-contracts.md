# Share a resource contract across modules

A module can publish a resource type and the operations that clients may perform on it. The defining module binds the provider and declares the resource's finalizer. Importing clients use the same nominal type and choose what to do on each ordinary outcome. This lets several clients share a resource protocol while making different decisions about retry and cleanup. [Module rule](../spec/SPEC.md#s-module-013) · [Writer contract and clients](../tests/modules/public-owning-contracts/sources.py)

## What crosses the module boundary?

In the box example, the library exports `Box`, `open` and `close`. An importing module names them through the alias `b`. The value returned by `b.open` still has the type declared by the library. Its terminal is the `close` selected by that declaration. Every type exposed through a public signature must itself be public, including the payloads of a named alternative. [Library declarations](../tests/modules/composition/boxes.vive) · [Importing client](../tests/modules/composition/entry.vive)

```vive
pub resource Box using close;
pub open(value:Value)->Result[Box,Done] = create_box;
pub close(take box:Box)->Result[Done,Done] = release_box;
```

The client can transfer a box through public helpers. Provider bindings that produce or consume it belong to its defining module. This applies even to a factory with zero owning inputs, because the owner appears in its result. A matching Core layout alone gives another module no authority to bind a new factory. At a native boundary, check the selected export ABI separately. A public Surface wrapper can settle its owners internally and return a copyable result to the host. [Authority cases](../tests/modules/public-owning-contracts/authority.py) · [Export rules](../spec/SPEC.md#vc-013)

## Execution checkpoint

The writer study demonstrates two client policies after a partial write. The provider receives bytes `[17,33]`, writes `17` and returns `DirtyLeft` with code 7 and the pending suffix `[33]`. One client retries. The other takes the returned dirty writer and discards the suffix. Its native trace records one discard, zero retries and a file containing `[17]`. The shared type forces both clients to settle the returned owner, while their code determines which operation does so. [Two client policies](../tests/modules/public-owning-contracts/POLICY.md) · [Qualification](../tests/modules/public-owning-contracts/QUALIFIED.json)

## Direct returned stored outcomes

A helper can return the provider's owning result for the caller to match. A second helper can forward that result through another visible Surface function. The original private-module fixture keeps the resource policy behind a scalar interface. Choose a public owning signature when the caller needs to decide how to settle the active alternative. [Private policy fixture](../tests/modules/private-owning-variants/CONTRACT.md) · [Provider return](../tests/modules/public-owning-returns/CONTRACT.md) · [Forwarding a Surface call](public-envelope-call-returns.md) · [Original design](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/owning-module-contracts.md)
