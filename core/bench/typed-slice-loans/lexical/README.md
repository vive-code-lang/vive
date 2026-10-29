# Forwarding two mutable children

`edit_lexical_halves` lends the two initialized ranges of a vector to `apply_siblings`. The caller gets its owner back on either ordinary exit. `edit_forwarded_halves` adds an ordinary typed forwarding call before reaching the same callback. Each exchange returns the displaced value into the caller's replacement slot. If a later exchange refuses, earlier edits remain in the root. [Direct client](halves.vive) · [Forwarded client](forward_pair.vive) · [Single-child helper](replace_child.vive)

From the repository root, build Core and run either client against the safe Rust control. The receiver compares 2,450 normal cases, 112 allocation-fault inputs and each of the six original payload identities. It writes the observed custody rows to the selected output directory. [Receiver](../check.py)

```sh
(cd core && lake build)
CC=gcc python3 core/bench/typed-slice-loans/check.py --client direct --out /tmp/vive-direct
CC=clang python3 core/bench/typed-slice-loans/check.py --client forward --out /tmp/vive-forward
```

A repeated child, an aliased parked owner and a fault with a parked mandatory resource each refuse during checking. [Repeated child](repeated_child.vive) · [Aliased owner](wrong_root.vive) · [Pending resource](parked_fault.vive)

## Swapping inside a child

`slice.swap child i j` checks both offsets against that child's own length before touching the backing. Equal valid indices succeed. A child can reverse its complete original residents without a replacement value. The checked reference operation preserves the backing capacity, allocation state and cells outside the child. [Library](../../../std/mutable_slice.vive) · [Reference and sibling proof](../../../Vive/Values/ExclusiveSliceBounds.lean)

At `98e46100` the public checker and normal native export rejected a swap through an immutable slice. The owning suite matched Rust 1.88 for 3,500 split/swap/reverse histories, comparing every original allocation's tag and release order. An independent 45-case reference replay and five setup allocation refusals passed. The forwarded-exchange regression suite retained its 2,450 stock histories. [Rust oracle](swap_stock.rs) · [Reproduction](check_swap.py)
