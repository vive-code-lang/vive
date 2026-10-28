# Forwarding two mutable children

`edit_lexical_halves` lends the two initialized ranges of a vector to `apply_siblings`. The caller gets its owner back on either ordinary exit. `edit_forwarded_halves` adds an ordinary typed forwarding call before reaching the same callback. Each exchange returns the displaced value into the caller's replacement slot. If a later exchange refuses, earlier edits remain in the root. [Direct client](halves.vive) · [Forwarded client](forward_pair.vive) · [Single-child helper](replace_child.vive)

From the repository root, build Core and run either client against the safe Rust control. The receiver compares 2,450 normal cases, 112 allocation-fault inputs and each of the six original payload identities. It writes the observed custody rows to the selected output directory. [Receiver](../check.py)

```sh
(cd core && lake build)
CC=gcc python3 core/bench/typed-slice-loans/check.py --client direct --out /tmp/vive-direct
CC=clang python3 core/bench/typed-slice-loans/check.py --client forward --out /tmp/vive-forward
```

A repeated child, an aliased parked owner and a fault with a parked mandatory resource each refuse during checking. [Repeated child](repeated_child.vive) · [Aliased owner](wrong_root.vive) · [Pending resource](parked_fault.vive)
