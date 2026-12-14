# Double-ended consuming vector iteration

`vector_into_iter<T>` consumes a vector and keeps its backing storage. `vector_into_next<T>` and `vector_into_next_back<T>` each return one complete value. Either operation can follow the other. On exhaustion both refuse and preserve the iterator. `vector_into_len<T>` reports the exact remaining count. The public operations accept a resource that requires explicit settlement.

`vector_into_remaining<T>` recovers the remaining elements in their original order and capacity. If a front vacancy separates the live regions, the checked compaction loop moves unread elements into it. `vector_into_release_empty<T>` frees an empty backing or returns a nonempty iterator intact. Dropping a disposable iterator releases its remaining values. A resource iterator must be drained, settled or transferred.

The [exhaustion proof](../../Vive/Core/Reference/Library/VectorInto/Exhaust.lean)
covers the shared check in iterator release and drain recovery. With
unread items, both operations restore the original cursor. Once the
cursor is empty, a drain returns its kept prefix and a consuming
iterator frees its backing.

The [Lean proof](Endpoints.lean) checks both normal outcomes on an actual Reference cursor frame. For any finite front/back history, the observed prefix, remaining interval and observed suffix reconstruct the original vector. The count matches the interval and the machine-word decrement cannot underflow. A rear move discards earlier front-bound and vacancy facts. Whole-procedure native refinement remains open.

The [fixture](trace.vive) interleaves front and back operations with hole creation, keep, last-kept loans, fused exhaustion and early recovery. It records the original allocation tokens and payload words at settlement. Run `python3 core/bench/vector-iteration/check.py --sanitize` to compare public and cursor histories with the [independent models](check.py) and Reference. The same command checks that a live loan, an occupied destination and a missing disposer prevent admission.

The word and owner clients instantiate the same [typed walk](workload.vive). The [lifecycle](measure.py) compares front-only, back-only and alternating consumption, plus alternating consumption of the first quarter followed by early destruction or recovering the remaining vector and popping all its elements. Rust uses `Vec::into_iter` and consumes the remaining iterator with `collect` when recovery is requested. C++ moves from the corresponding ends of an owned vector. Each representation observes the same order-dependent digest and remaining length. No DefraDB application substitution was measured.

[Native results and raw evidence](results/RESULTS.md) cover both sizes, all five consumption patterns, and separate allocation and guest-instruction observations.

## Check alternating front and back reads

The fixture closes or recovers the iterator at different prefixes and checks the remaining owners. From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run the probe.

```sh
lake env python3 bench/vector-iteration/check.py --sanitize
```
