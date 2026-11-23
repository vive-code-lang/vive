# Checked hashmap entry procedures

Six independent [histories](CASES.json) run through the ordinary public
[Source client](application.vive). The client is mode-dispatched and keeps one
owned map per mode: mode 0 removes a displaced wrapped-chain resident through
remove_entry and checks the returned stored pair plus the surviving peer;
mode 1 refuses a missing key with the map, its residents and capacity
unchanged; mode 2 takes full-word boundary pairs with distinct key and value
words through take_entry and drains to empty; mode 3 removes and reinserts
with a different value; mode 4 composes take_entry and remove_entry over the
backshifted home-bucket chain and verifies the survivor through get; the
final history refuses the initial allocation. The Removal outcome publishes
the stored key and value on Ok; Err(Empty) reconstructs the declared
singleton. The tuple payloads are (removed key, removed value, final length).

| Check | Actual exit and scope |
| --- | --- |
| Provider plans | pinned map_remove_entry (wordViews [1], Ok outputs [2,3]) and map_take_entry (plain word path) before the client was authored |
| Preparation probe | 0 for both emitted Core modes and six Reference rows; the reference adapter (ref.local before the call, both-edge reference and home drops) verified at every remove_entry site in both modes |
| Corrected focused run | 0, ten methods, 60.297 s, including both plans, the adapter profile refusal for a take-mode owner, S_ENTRY refusals, both call modes, Core admission, and per-history allocation attempts |
| Reference | 0, twelve observations (six histories across inline and shared) |
| Native | 0, 18 commands and 36 observations through inline/shared O0, O2, and ASan+UBSan; the runner verifies the reference-adapter site shape at every remove_entry call |
| Cleanup | Six native hosts retired, 1409024 allocated bytes |

The frozen fixture is at `376eccd5a`. The tested Source, facade and test
files are recorded at that revision and the existing Core tools were built
from `bc6e03264`; the Surface compiler additionally carries the wordViews
adapter and the earlier leaf-profile changes. The standalone Source check
exits 2 for this provider-linked application; the supported path emits Core
through the public export command. Neither entry procedure allocates, so
every history spends exactly the initial backing attempt. The reference
borrow closes before either Source arm in both call modes, and the adapter
profile refuses non-edit owners (pinned by the take-mode regression). An
independent blind audit matched all six rows and the backshift arithmetic.
These finite tests do not broaden provider authority or establish database
parity.

## Placement correction (2026-11-23)

The collision-related rows (`remove-entry-present`, `mixed-entry-verbs`) were
frozen before `dc691c7e8` switched word keys to Fibonacci hashing: the word
digest is now `key *% 11400714819323198485` and the home bucket is the high
log2(capacity) bits of that product (`hm_word_home` via `mulHi`), not the old
low-bit fold. Their six histories still pass unchanged at the current
revision, but their wrapped-chain and backshift claims describe the old
placement: keys 12, 17 and 27 now land in distinct home buckets 3, 4 and 5
of the eight-bucket initial table, so those rows no longer exercise a wrapped
chain. The three rows added after this note
(`fibonacci-wrap-home-remove`, `fibonacci-wrap-upsert-in-place`,
`fibonacci-wrap-displaced-remove`, modes 6-8) restore current-placement
collision coverage: keys 8, 16 and 21 share home bucket 7, so the second and
third residents wrap into buckets 0 and 1; the histories remove the
first-inserted home resident (stored pair returned, both wrapped survivors
backshifted across the mask boundary and still reachable), remove a displaced
resident (its survivor backshifts from bucket 1 into bucket 0), and upsert a
wrapped resident in place (replacement visible through the wrapped probe,
insert-only duplicate keeps the replaced value, seed intact, no growth).
Placement was verified by computing the product home for each key and by the
core IR of `hm_word_home` (`mulHi` over `mask + 1`); the Reference and both
call-mode exports admit and match every frozen row, historical and new, at
the working revision with nine histories.
