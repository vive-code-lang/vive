# Repeating a typed field

Vive recognizes a store of one invariant word followed by a matching cursor increment, a countdown, and a branch back to the store. A complete, nonempty run with a representable value can use a counted C loop. It writes at the same byte offsets, using the original field layout. If the value or the complete extent does not fit, the original loop determines which writes commit and where it stops. An initial count of zero also takes that loop.

The selector records the four original instructions and their successors. The proofs connect each selected store and both counter updates to the reference machine, show that the counters cannot change the stored value or descriptor, and establish the representable exit index. [Loop selector](../../../Vive/Values/Optimize/RepeatedStores.lean) · [Reference proofs](../../../Vive/Values/RepeatedStoreBounds.lean)

From a built Core checkout, run `python3 bench/optimizer/repeated-stores/check.py --cc gcc-13` or pass `--cc clang-18`. The suite covers all nine layouts, zero and maximum word counts, oversized values, short destinations, unaligned starts, and a stored value which changes with the counter. It compares the returned cursor, count, status and all destination bytes with the scalar model, including refusals after a successful store.
