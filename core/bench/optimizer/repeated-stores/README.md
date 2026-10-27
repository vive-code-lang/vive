# Repeating a typed field

Vive recognizes a store of one invariant word followed by a matching cursor increment, a countdown, and a branch back to the store. A complete, nonempty run with a representable value can use a counted C loop. It writes at the same byte offsets, using the original field layout. If the value or the complete extent does not fit, the original loop determines which writes commit and where it stops. An initial count of zero also takes that loop.

One-, two-, four- and eight-byte fields use native counted stores. For three-byte fields, a speed-optimized x86-64 Clang build encodes the word once in its declared byte order and copies those three bytes on each iteration. Other targets use the original three-byte store loop.

The selector records the four original instructions and their successors. For a complete nonempty run, `Loop.exec_complete` proves that executing the reference machine for four instructions per field reaches the same continuation with the expected cursor, zero count, ordered memory writes and remaining instruction fuel. It assumes a representable view length and word and enough bytes for all fields. [Loop selector](../../../Vive/Values/Optimize/RepeatedStores.lean) · [Reference proofs](../../../Vive/Values/RepeatedStoreBounds.lean)

From a built Core checkout, run `python3 bench/optimizer/repeated-stores/check.py --cc gcc-13` or pass `--cc clang-18`. The suite covers all nine layouts, zero and maximum word counts, oversized values, short destinations, unaligned starts, and a stored value which changes with the counter. It compares the returned cursor, count, status and all destination bytes with the scalar model, including refusals after a successful store.
