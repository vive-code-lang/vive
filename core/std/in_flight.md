# Keep an owner until work finishes

Use `in_flight` when an operation can outlive the call that started it.
After acceptance, move its fence and the resources it still uses into
one `InFlight<J,T>`. The result is opaque and has no implicit disposer.
The [executable example](tests/sync/flight.vive) keeps a batch of pages
alive across a failed poll.

```vive
flight_hold job batch pending either
invoke flight_retire pending budget batch outcome reason else waiting
```

The fence type implements `Fence`. It chooses the types of `Outcome`
and `Reason` and the unit of `budget`. Its `retire` method consumes
the fence when the operation can no longer touch the held resources.
If execution failed, report that failure in the terminal outcome.
A refusal returns the live fence and a reason. The wrapper restores
the pending value on that exit.

The provider must associate the correct owners with accepted work,
prevent conflicting access through external aliases and establish
completion. The compiler checks custody in Vive. It cannot verify
a device's completion signal. Keep payloads in stable backing
storage. Moving a descriptor does not pin an inline field or
extend the lifetime of a borrowed pointer. Cancellation alone
does not establish completion.

## Reserve a batch from a pool

The independent `reservation` module treats a buffer as a stack of
available items. Use a second, empty buffer with room for the grant.
Neither operation allocates or requires the items to be copyable.

* `pool_reserve` moves the last `count` items into an opaque
  `Reservation<T>` in pop order. Other requests can use the remaining
  pool. Refusal returns the empty or unsuitable spare unchanged.
* `pool_items` lends a read-only slice in grant order. End the loan
  before moving the batch.
* `pool_settle` keeps the first `keep` items in the returned buffer
  and pushes the rest back in reverse order. Zero rolls back the
  whole reservation. An invalid count or insufficient return space
  leaves the pool and batch unchanged.

The caller supplies the return pool. Use distinct element types for
pools whose items cannot be exchanged. With no intervening changes,
a rollback restores the original stack order. Reserving costs one
move per granted item. Settling costs one move per returned item.
