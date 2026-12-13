# Copied word-map upsert

The [typed client](application.vive) replays these histories with `std.map`.
See the [map controls](../hashmap/README.md) for commands.

## Draft qualification

Six independent [histories](CASES.json) run through the ordinary public
[Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/hashmap-upsert/application.vive). The client is mode-dispatched and keeps one
owned map per mode: mode 0 replaces in place behind an insert-only duplicate
guard, inserts an absent key beside a retained peer, and removes the upserted
value again; mode 1 replaces a resident displaced through a wrapped probe chain
(keys 12 and 27 share home bucket 7) and removes it; mode 2 fills the live
capacity, replaces an existing key at full capacity without allocating, and
grows on the next absent key with the growth denied; mode 3 grows a zero-reserve
map on its first upsert with that growth denied. [Allocation
rules](ALLOCATION-RULES.md) are derived from the retained provider source.

| Check | Actual exit and scope |
| --- | --- |
| Existing library | 2, missing member at S_VISIBILITY |
| Preparation probe | 0 for both emitted Core modes and six Reference rows after the first candidate failed; corrected expectations were hand-derived from the provider before that verification |
| First frozen candidate | 1, every success history returned Unexpected and the derived tuples used the wrong payload width; its Reference output is retained as a separate local receipt |
| Corrected focused run | 0, eight methods, 15.191 s, including the plan, both call modes, Core admission, and per-history allocation attempts |
| Reference | 0, twelve observations (six histories across inline and shared) |
| Native | 0, 18 commands and 36 observations through inline/shared O0, O2, and ASan+UBSan |
| Cleanup | Six native hosts retired, 2301952 allocated bytes |

The frozen fixture is at `6ff959774`. The tested Source, facade and test files
are recorded at `75f53de11` and the existing tools were built from `bc6e03264`.
The standalone Source run command exits 2 for this provider-linked application;
the supported path emits Core through the public export command. The inline
export of this client exceeds the default 8 MiB interpreter stack inside the
Core checker's binding preparation when interpreted under `lean --run`; the
reference subprocess raises its soft limit and the compiled Core admission and
native runs are unaffected. The denied growth leaves the table, its residents
and capacity intact, and a refused `map_put` returns the incoming key and value
on its failure edge. An intermediate strengthening of the growth-preservation
guard used a key outside the filled range, failed both call modes, and is
retained as a second separate local receipt. These finite tests do not broaden
provider authority or establish database parity.

## Placement correction (2026-11-23)

The `wrapped-chain-replace` row and the mode 1 wrapped-probe narrative were
frozen before `dc691c7e8` switched word keys to Fibonacci hashing (word
digest `key *% 11400714819323198485`, home bucket = high log2(capacity) bits
of the product). Their histories still pass at the current revision, but the
wrapped-displacement claims describe the old placement: under the current
Fibonacci home, seed key 12 lands in bucket 3 and key 27 in bucket 5 of the
eight-bucket initial table, so the recorded upsert no longer replaces a
displaced resident through a wrapped probe. The upsert-in-place semantics
themselves are placement-independent and remain covered. Current-placement
collision coverage lives in the entry-procedure packet's new rows
(`fibonacci-wrap-home-remove`, `fibonacci-wrap-upsert-in-place`,
`fibonacci-wrap-displaced-remove` in
[../hashmap-remove-entry/CASES.json](../hashmap-remove-entry/CASES.json)),
which use keys 8, 16 and 21 sharing home bucket 7; the upsert row replaces a
wrapped resident in place through the wrapped probe with the seed intact.
