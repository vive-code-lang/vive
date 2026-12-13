# Copied word-map removal

The [typed client](application.vive) replays these histories with `std.map`.
See the [map controls](../hashmap/README.md) for commands.

## Draft qualification

Three independent [histories](CASES.json) run through the ordinary public
[Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/hashmap-remove/application.vive). Word keys 12, 17, and 27 hash to the last
bucket of the eight-bucket table, so the chain wraps. Removing its head
keeps the surviving values reachable. The client reinserts the first key,
removes a stored zero, and checks that a second removal misses. It also
checks an absent-key query, the unchanged usable capacity, and final length.
Other histories use full-width key boundaries and refuse initial allocation.

| Check | Actual exit and scope |
| --- | --- |
| Existing library | 2, missing member at S_VISIBILITY |
| Preparation probe | 0 for both emitted Core modes and six Reference observations with an isolated binding |
| First focused run | 1, emitted relative imports were written one directory too deep in the new test |
| Corrected focused run | 0, seven methods, 13.839 s, including six Reference observations, Core admission, and selection contracts |
| Native | 0, 16 commands and 18 observations through inline/shared O0, O2, and ASan+UBSan |
| Cleanup | Six native hosts retired, 503808 allocated bytes |

The frozen fixture is at `42e44c112`. The tested Source and test files are
recorded at `2961679cd` and the existing tools were built from `bc6e03264`.
The standalone Source run command exits 2 for this provider-linked application;
the supported path emits Core through the public export command. The full
native tuples check the initial allocation and final free, zero live blocks,
and no further allocation during the successful histories. The first focused
failure remains a separate local receipt. These finite tests do not broaden
provider authority or establish database parity.

## Placement correction (2026-11-23)

The `wrapped-chain` row was frozen before `dc691c7e8` switched word keys to
Fibonacci hashing (word digest `key *% 11400714819323198485`, home bucket =
high log2(capacity) bits of the product). Its history still passes at the
current revision, but its premise describes the old placement: keys 12, 17
and 27 no longer share the last bucket of the eight-bucket table (they now
land in distinct home buckets 3, 4 and 5), so the recorded chain does not
wrap and the removal no longer backshifts across the mask boundary. The
plain-removal control itself stays valid. Current-placement collision
coverage lives in the entry-procedure packet's new rows
(`fibonacci-wrap-home-remove`, `fibonacci-wrap-upsert-in-place`,
`fibonacci-wrap-displaced-remove` in
[../hashmap-remove-entry/CASES.json](../hashmap-remove-entry/CASES.json)),
which use keys 8, 16 and 21 sharing home bucket 7 under the Fibonacci
placement.
