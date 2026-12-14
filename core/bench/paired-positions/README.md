# Positions tied to two exact views

An opaque record declared `paired left right` owns two single-view positions. The names identify fields, independent of their physical order and any other record fields. The two view types come from those positions. A slot such as `pos:PairPos@a&b` retains the exact ordered pair throughout its lifetime. Packing, unpacking, moving and calling through a different view order are refused. The view identities are checked at compile time and occupy no runtime fields.

`pair_open` fills the fields in declaration order, `right marker left`. `PairPos(RowPos(0), 7, move left)` constructs a fresh position at `b` and takes an existing one at `a`. `pair_next` uses `with edit` to unpack both positions and restore them on either exit.

An item returned by `pair_next` can come from `@a|b`. The client can keep the item while advancing or closing the position. The two source views must stay alive while the item is held. The client walks separate rows and two views of the same row, including repeated exhaustion. [Typed client](walk.vive) · [Behavior and substitution checks](check.py)

The [single-view walk](../scoped-records/walk.vive) reads a borrowed item after both iterators close. A [position anchored via a field](../scoped-records/projected.vive) needs `using child := &view.left` and a position tied to `child` for both construction and unpacking. The [owning-export check](../scoped-records/check_host.py) refuses a [freestanding position](../scoped-records/host-boundary.vive) and compiles the same record without an anchor.

From `core/`, run `lake build vive nativeC nativeOwn`, then `CC=gcc python3 bench/paired-positions/check.py --sanitize`. The test walks two independent rows and two aliases of the same row. It compares native and sampled Reference results with an index model, then checks that declaration metadata preserves both roles. For a result that may come from either input, see [multiple possible origins](../borrow-origins/README.md).
