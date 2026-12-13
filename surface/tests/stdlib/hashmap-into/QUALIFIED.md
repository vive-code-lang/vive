# Consuming map iterator

The [typed client](application.vive) checks the remaining length and release of an iterator that owns the map.
[Run the controls](../hashmap/README.md) with packet `hashmap-into`.

## Draft qualification

Three independent [histories](CASES.json) run through the ordinary public
[Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/hashmap-into/application.vive). The client is mode-dispatched and each
mode takes one owned map: mode 0 inserts three entries, converts the map
with into_iter, reads into_len at three, and releases the untouched
iterator; mode 1 empties the map through three removals first, converts the
empty map, reads into_len twice at zero (into_len takes the iterator by
edit, so repeated reads change nothing), and releases the empty iterator;
mode 2 refuses the initial allocation. The tuple payload is (into_len at
conversion, live capacity, mode-local evidence mask). Because into_iter
takes the map, every history settles its owner in every path: the
into_iter Err payload rebinds the returned map, and each unexpected branch
binds the release of the map or iterator it still holds before the ordinary
return. Even release_into's own Err arm consumes its owner, because the
member takes the iterator and both payloads are scalars.

| Check | Actual exit and scope |
| --- | --- |
| Provider signature | `map_into_iter` read from `core/std/owned_hash_map.vive` before the client was authored: `map_into::iter take map -> iter ! map`, one live formal, no refusal mode |
| Source check | 0, profile scalar-0, 27 facade functions against the current `surface/std/hashmap.vive` copied to a temporary `std/hashmap.vive` |
| Emitted Core | 0 for both `inline` and `shared` export modes; both programs Core-admitted (`vive check`, 141 procedures inline, 143 shared) |
| Reference | 0 for both call modes, six observations (three histories × inline/shared); every tuple, `allocation_attempts` 1, `elements_held` 0 and `fault` null matched the hand-frozen rows |

The frozen rows were hand-derived from the Core into internals
(`map_into::iter` unpacks and repacks the map without allocating; into_len
reads the retained backing's length; removals retain the backing, so the
live capacity stays six) and matched the Reference interpreter row for row
on the first run, in both call modes.

The into_iter Err arm is admitted Source but runtime-unreachable, the same
finding the deque into-iterator packet froze: the conversion allocates
nothing beyond the initial `init`, and the Reference allocator counts only
the backing's `slots.init`, so no `deny_allocation` index can select the
refused arm. A denial probe on the emitted inline program confirmed it:
deny 1 through 4 are inert and all return the mode-0 words `[0,3,6,15]`
with `allocation_attempts` 1, while deny 0 refuses the initial allocation
as `[1,0,0,0]`. The Err arm only rebinds and releases the returned map.
The into_len Refused arm and the scalar Err arms of release_into are
likewise unreachable in these histories.

Because into_iter consumes the map, nothing observable follows
release_into: each history returns right after settling the iterator, and
no history reuses the consumed map — the Err path of into_iter, which
would hand the map back, is the only route to a surviving map and it never
runs.

Limits: these are finite histories over one three-entry map with keys and
values fixed at inputs 1,2,3,4; they observe only the scalar Result words
and the Reference allocator counters, cover no native execution, and no
allocation-denied conversion exists to deny. into_next is not exposed on
the facade (pair-yielding, skipped), so no history consumes entries out of
an iterator, no release arm runs after a refused conversion, and no generic
key or value type is covered. They do not broaden provider authority or
establish database parity.
