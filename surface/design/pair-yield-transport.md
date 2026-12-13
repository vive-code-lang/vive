# Reading both the key and value of a map entry

Use typed `std.map` for a catalog walk that needs both fields of each entry.
Choose the operation according to who should own the fields after the call.
[Typed map guide](../../core/std/map.md)

| Operation | What a successful step gives the caller |
| --- | --- |
| `iter_next(view,cursor,key,value)` | Borrowed references to both fields. Keep the same view as the cursor advances. End the loans before editing the map. |
| `drain_next(held,key,value)` | Ownership of the key and value. The caller must settle each field it owns. |

## When the word hashmap is required

The brace `std.hashmap` facade exposes ownership transfer into a drain or
consuming iterator, length queries and finalizers. It has no public
`drain_next` or `into_next`. Its `drain_finish_empty` can return the map
only if the drain is already empty. Acquiring a nonempty drain through this
facade therefore leaves destructive release as the way to settle it.
[Public declarations](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/hashmap.vive) · [Resource contract](../spec/SPEC.md#owning-word-map-resource-operations)

A private experiment bound the Core operations in an isolated copy of the
defining module. A named alternative carries the two full-width words on a
successful step and an empty marker on exhaustion. The iterator retains its
backing on each path. This allows a single step to transfer a pair without
losing any bits or advancing twice. An earlier attempt to import the binding
failed visibility checking. [Private pair replay](../tests/stdlib/hashmap-pair/QUALIFIED.md)

## Borrowing just keys or values

The provider binder requires each argument of a carrier for a borrowed
iterator to be a word. The Core projections `MapOnlyKeys` and
`MapOnlyValues` introduce a third, nominal mode argument. The binder
therefore refuses those carriers before registering a role for the brace
facade. [Carrier checks](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Provider/Residents.lean)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/pair-yield-transport.md)
