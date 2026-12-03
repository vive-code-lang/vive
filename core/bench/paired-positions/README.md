# Positions tied to two exact views

A private record declared `paired left right` owns two single-view positions. The names identify fields, independent of their physical order and any other record fields. The two view types come from those positions. A slot such as `pos:PairPos@a&b` retains the exact ordered pair throughout its lifetime. Packing, unpacking, moving and calling through a different view order are refused. The view identities are checked at compile time and occupy no runtime fields.

An item returned by `pair_next` can instead come from `@a|b`. The client can keep the item while advancing or closing the position. The two source views must stay alive while the item is held. The client exercises distinct trees of values and distinct views of one owner, including repeated exhaustion. [Typed client](walk.vive) · [Behavior and substitution checks](check.py)

From `core/`, run `lake build vive nativeC nativeOwn`, then `CC=gcc python3 bench/paired-positions/check.py --sanitize`. The test walks two independently allocated rows and two aliases of the same row. It compares native and sampled Reference results with an index model, then checks that declaration metadata preserves both roles. For a result that may come from either input, see [multiple possible origins](../borrow-origins/README.md).
