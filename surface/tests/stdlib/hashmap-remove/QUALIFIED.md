# Copied word-map removal

Three independent [histories](CASES.json) run through the ordinary public
[Source client](application.vive). Word keys 12, 17, and 27 hash to the last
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
