# HashMap entry and resource custody

`map_entry` hashes and probes a candidate once. A hit returns the original value and a `MapEntry` ticket holding the resident key. The caller can put a value back with `map_close` or remove the binding with `map_occupied_remove`. A miss yields a `MapVacant` ticket holding the candidate, its hash, and the first vacant position. `map_vacant_close` gives the candidate back. `map_vacant_insert` uses the saved position when the table has room and the saved hash after growing. Allocation refusal returns the ticket and the incoming value for retry or cancellation. Both ticket kinds expose their key through a shared reference.

Growth allocates the new slots before transferring residents one by one. Each successful `slots.move` transfers a whole key/value bucket into a vacancy. Releasing the old slots requires that they be empty. On removal, the table moves a resident back only if its lookup would encounter the hole first. Lean proves this test for the two masked UInt64 subtractions used by the map, including wraparound. The theorem covers the relocation decision. The typed slot operations and the native allocator have separate model and execution evidence. [Linear-probe proof](../../Vive/LinearProbe.lean) · [Sparse custody model](../../Vive/OwnedSlots.lean)

The resource test holds an explicitly settled value in the table. It constructs two different keys with the same full hash, fills and grows the table, denies each physical allocation in turn, retries or cancels a vacant ticket, replaces or removes occupied values, and drains the remainder in key order. The allocator checks original payload identities and settlement order against a Python dictionary. A second client distinguishes separately allocated equal query and resident keys. Negative clients try to dispose of an unsettled table or consume a ticket with an outstanding key reference.

```sh
CC=gcc python3 bench/map-entry/check.py --sanitize
```
