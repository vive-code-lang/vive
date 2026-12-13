# Word set

The [typed client](application.vive) checks replacements, removals and cleanup when storage growth is refused.
[Run the controls](../hashmap/README.md) with packet `hashset`.

## Draft qualification

Five independent [histories](CASES.json) run through the ordinary public
[Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/hashset/application.vive) over all ten members of the `std.hashset`
facade. The client is mode-dispatched and each mode takes one owned set
initialized at four: mode 0 inserts three residents, probes membership
(contains finds each resident and misses the absent fourth key), and reads
len three and capacity four; mode 1 transfers one resident out through
take_item (the stored value word equals the inserted key), removes another,
and exercises the absent-key refusals of both members; mode 2 clears a
three-resident set, reads the emptied length, reinserts a fresh key into the
retained backing and confirms a cleared key is gone; mode 3 grows the table
twice — four residents fill the four-slot init backing, reserve(+4) rehashes
to eight, four more inserts fill the eight-slot table, and the ninth insert
doubles it to thirty-two — then confirms every resident survives; mode 4
refuses the initial allocation. The tuple payload is (final len, final
capacity, mode-local evidence mask). Every history settles its owner in
every path: each unexpected branch binds the release of the set it still
holds before the ordinary return, and release's own Err arm consumes its
owner, because the member takes the set and both payloads are scalars.

| Check | Actual exit and scope |
| --- | --- |
| Provider signature | the ten Core procedures read from `core/std/owned_hash_set.vive`'s declarations snapshot (`surface/vive core-api`) before the client was authored: `set_init ?set reserve -> set`, `set_len`/`set_capacity_ref` ref views -> word, `set_contains edit set edit query -> found`, `set_insert edit set take item -> inserted ! item` (the item formal is err:true — the Err exit returns the uninserted item word), `set_take edit set edit query -> stored`, `set_erase edit set edit query` (no Ok payload), `set_clear`/`set_reserve` edit set, `set_drop take set` |
| Source check | 0, profile scalar-0, 15 functions (10 facade members + run + 4 histories) against the current `surface/std/hashset.vive` copied to a temporary `std/hashset.vive` |
| Emitted Core | 0 for both `inline` and `shared` export modes; both programs Core-admitted (`vive check`, 116 procedures each = 111 provider + 5 client) |
| Reference | 0 for both call modes, ten observations (five histories × inline/shared); every tuple, `allocation_attempts`, `elements_held` 0 and `fault` null matched the hand-frozen rows on the first run |

The frozen rows were hand-derived from the Core chained-table internals and
matched the Reference interpreter row for row on the first run, in both call
modes. The chained set differs from the open-addressing word map in three
ways the rows pin down: `capacity` reports the raw dense slot count with no
quarter-slack, so `init(4)` reserves exactly four slots (the map's `init(4)`
reports live capacity six); `set_reserve` grows to the smallest
power-of-two floor-four capacity at or above live plus additional (live four
plus four rehashes to eight); and an insertion into a full table doubles the
current capacity with a shift of two (top at eight grows to thirty-two,
where the map grows to the smallest adequate power of two). take and remove
recycle their slot onto the free list, so len drops while capacity stays,
and clear resets the directory and free list while retaining both backing
allocations, so the reinsert reuses the four-slot backing. Each history's
`allocation_attempts` also pins the two-allocation init: `slots.init` for
the dense cells plus `owner.new` for the directory (modes 0-2 show two,
mode 3 shows two plus the reserve rehash's two plus the growth rehash's
two, and the refused init shows the single denied attempt).

The insert Err arm is admitted Source but unreachable in the ordinary
histories: within the four-slot backing the three ordinary inserts never
allocate, and a duplicate key is not a refusal — `set_insert` reports
`inserted` zero through the Ok exit. A denial probe on the emitted inline
program confirms the arm's behavior at the growth rehash: deny 0 and deny 1
(the two init attempts) refuse init as `[1,0,0,0]`; deny 2 and deny 3 refuse
the reserve rehash's `owner.new`/`slots.reserve`; deny 4 and deny 5 refuse
the ninth insert's growth rehash, all four returning Unexpected `[2,0,0,0]`
with the set packed back and settled by the Err arm; deny 6 is inert. Modes
0-2 make no allocation beyond init's two, so deny 2 and later are inert
there (probed: unchanged words, `allocation_attempts` 2).

The Core insert refusal carries the uninserted item word back through the
Err exit into the taken item formal — the "item word into the Refused slot"
the facade probe report noted (`set_insert ... -> inserted ! item`, item
formal err:true in the declarations snapshot). The facade's unit `Refused`
adapter materializes the client-visible Err payload as the constant zero:
the emitted inline program's insert Err continuation sets the payload word
to zero and drops the returned item. No history can observe the item word
through the facade, and the Err arms only settle the set. The same unit
adapter covers the take_item and remove absent-key refusals, which — unlike
the insert refusal — are reachable without any denial, and mode 1 exercises
both (evidence bits 2048 and 4096).

Limits: these are finite histories over one four-slot set with keys fixed at
inputs 1,2,3,4 plus five synthesized offsets (first+10 through first+50);
they observe only the scalar Result words and the Reference allocator
counters, cover no native execution, and no generic key type. The
duplicate-insert Ok(0) arm, the reserve overflow guard, and the iteration,
cursor, filter and algebra Core procedures (not exposed on the facade) are
not exercised. They do not broaden provider authority or establish database
parity.
