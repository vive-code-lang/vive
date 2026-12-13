# Map drain

The [typed client](application.vive) checks the empty map recovered from a drain and the release of its storage.
[Run the controls](../hashmap/README.md) with packet `hashmap-drain`.

## Draft qualification

Three independent [histories](CASES.json) run through the ordinary public
[Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/hashmap-drain/application.vive). The client is mode-dispatched and each
mode takes one owned map holding (first,first+10) through
(fourth,fourth+10): mode 0 drains the four-entry map and leaves every
resident unconsumed — drain_len reads four before and after the refused
finish, and drain_finish_empty hands back the drain with all four residents
still packed inside, which release_drain then destroys; mode 1 empties the
map through four removals first, so the drained range is empty from the
start, drain_finish_empty returns the map (length zero, empty, retained
live capacity six), and the returned map is released last; mode 2 refuses
the initial allocation. The tuple payload is (remaining drain length, live
capacity, mode-local evidence mask). Because drain takes the map, every
history settles its owner in every path: the drain Err payload rebinds the
returned map, and each unexpected branch binds the release of the map or
drain it still holds before the ordinary return. Even release_drain's own
Err arm consumes its owner, because the member takes the drain and both
payloads are scalars.

| Check | Actual exit and scope |
| --- | --- |
| Provider signature | `map_drain` read from `core/std/owned_hash_map.vive` before the client was authored: `fn drain take map -> drain ! map`, exactly one live formal (the map) with no first/stop, matching the facade probe report |
| Source check | 0, profile scalar-0, 27 facade functions against the current `surface/std/hashmap.vive` copied to a temporary `std/hashmap.vive` |
| Emitted Core | 0 for both `inline` and `shared` export modes; both programs Core-admitted (`vive check`, 143 procedures each) |
| Reference | 0 for both call modes, six observations (three histories × inline/shared); every tuple, `allocation_attempts` 1, `elements_held` 0 and `fault` null matched the hand-frozen rows |

The frozen rows were hand-derived from the Core drain internals (`map::drain`
packs the map into a drain without allocating; `drain_finish_empty` refuses
over a nonempty range and returns the map over an empty one; removals retain
the backing, so the live capacity stays six) and matched the Reference
interpreter row for row on the first run, in both call modes.

The map_drain refusal path is noted, not qualified: `map_drain` has no
refusal mode at all — the conversion neither guards nor allocates, so there
is no first/stop range and no denial index that can select the Err arm. A
denial probe on the emitted inline program confirmed it: deny 1 through 4
are inert and all return the mode-0 words `[0,4,6,63]` with
`allocation_attempts` 1, while deny 0 refuses the initial allocation as
`[1,0,0,0]`. The Err arm is admitted Source but runtime-unreachable for this
binding and only rebinds and releases the returned map. The same holds for
the drain_len Refused arm and the scalar Err arms of release_drain.

drain_next is not exposed on the facade (pair-yielding, skipped), so no
history consumes entries out of a drain: a drain keeps every resident until
drain_finish_empty or release_drain settles it, which is why the "full
drain" history empties the map through removals before converting.

Limits: these are finite histories over one four-entry map with keys and
values fixed at inputs 1,2,3,4; they observe only the scalar Result words
and the Reference allocator counters, cover no native execution, and no
allocation-denied conversion exists to deny (the conversion allocates
nothing beyond the initial `init`). The finish-Ok arm over a nonempty drain,
the drain_len Refused arm and the scalar Err arms of release_drain are
admitted but unreachable in these histories, and no generic key or value
type is covered. They do not broaden provider authority or establish
database parity.
