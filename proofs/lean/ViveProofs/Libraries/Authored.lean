-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Report

/-!
# Authored Core library contracts

From `proofs/lean`, run `lake env lean --run tools/CoreLibrary.lean` for a
JSON line per file in `core/std` and `core/std/native`. Pass explicit file
or directory paths to select a smaller set. For example, the following
command inventories the raw UTF-8 provider.

```sh
lake env lean --run tools/CoreLibrary.lean ../../core/std/utf8.vive
```

`discover` replays a captured Core file and its imports.
`Inventory.admitted` identifies its compiler result, and `exact` identifies
each public declaration in its root and the matching projected signature.
The signature gives type parameters, loan origins and each slot’s
occupancy on entry, success and ordinary refusal. `covered` proves that
every declaration receives at least one query. The default examples use
words for generic parameters, declared floating widths, or explicitly
listed method bindings. A client can choose other types with
`Inventory.query`.

An ordinary root uses the original checked program. For a generic
instance, `prepare` adds a caller with the instantiated parameter types
and the declaration’s two exit frames, then checks the augmented
program. `Selected.picked` identifies the resulting graph through the
compiler’s ordinary root reader. `Selected.forwarded` identifies the
worker named by the caller’s sole call.

The `functional` field describes the selected instance.

| Status | Meaning |
| --- | --- |
| `proved` | The rule gives its input domain, success, refusal and frame effects. `issued` obtains the actual certificate. `Certificate.executed` gives the model’s exact result and memory within `fixed + rate × units` serial Reference instructions. |
| `open` | Selection succeeded. The inventory retains the signature and worker identity, with the independent model still open. |
| `selectionError` | The request retains the diagnostic from checking its caller or selecting its graph. A generic method can require an implementation from the consuming package. |
| `mismatch` | A registered model exists. Its reader could not establish the contract on the selected worker. |

`Authored/Catalog` contains the model registrations. Use `Rule.certify`
with a query from `Inventory.query` to retrieve a typed certificate for a
particular model. `Catalog.project` uses `Adapter.Layout` to specify a raw
exit frame in terms of a sequence model. The layout selects the tag,
owner and scalar payload, including loans and record fields. Its reader
checks the actual selected worker against that frame and the model’s
post-memory for every input. `checks/Authored.lean` exercises both the direct and
generic routes on captured source. `Standard.certify` checks the Surface
facades with their public result tags and calling conventions.

The contracts in `Vive.Core.Reference.Library.Collection` take an
`Input` assigning named words, arbitrary values and typed storage to
the fields of a declaration. `Input.bind` supplies a buffer, sparse
allocation, shared subarray or consuming compaction cursor. A model
selects an ordinary outcome from these inputs and specifies every
returned slot and release. Its selected worker must realize that
contract for **every** assignment. A query can instantiate the source
with records or owners as well as words. The report identifies the
particular type tuple checked.

`Sequence.sub_exact` and `split_exact` give absolute descriptor endpoints
for the original backing array. `Iterator.skip_exact` and `step_exact`
identify the indexed loan and the next interval for an anchored iterator,
and `Window.moves` gives its remaining length. `Handle.retain` and
`dispose` describe both outcomes of empty-only release, including the
order of auxiliary releases. These laws use natural-number bounds when
converting stored words to positions. The raw rules provide each exit
frame even when a caller supplies invalid endpoints.
-/
