# Checked word-map membership and emptiness

The [typed client](application.vive) replays these histories with `std.map`.
See the [map controls](../hashmap/README.md) for commands.

## Draft qualification

Six independent [histories](CASES.json) run through the ordinary public
[Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/hashmap-membership/application.vive). The client is mode-dispatched and keeps one
owned map per mode: mode 0 walks the membership lifecycle from an empty map
through an empty-map miss, a present hit, an absent miss, removal and restored
emptiness; mode 1 checks both sides of a wrapped probe chain (keys 12 and 27
share home bucket 7, so 12 displaces into bucket 0 and both probes still hit);
mode 2 probes a table filled to its live capacity without allocating; mode 3
checks the full-word key and value boundaries; the fifth history refuses the
initial allocation; the sixth grows the table through a seventh upsert, probes
membership after the rehash, removes a displaced resident and probes its
successor. The removed resident's successor slot is vacant, so the successor
probe hits by ordinary probing and no backshift move occurs; the history
demonstrates growth-rehash survival, not the backshift path. The frozen case
name `growth-and-backshift-membership` predates that correction; renaming the
frozen fixture would require re-qualification, so the name is a known
deliberate residue covered by this receipt. Both queries are total on their single ok exit: contains
reports the probe outcome as Bool and never refuses; is_empty mirrors the len
refusal channel while `map_is_empty` always answers. The declared Err arms are
unreachable for these checked word bindings; they exist because the ordinary
facade result shape requires an Ok/Err pair, matching the vacuous Refused arms
of len and capacity.

| Check | Actual exit and scope |
| --- | --- |
| Existing library | 2, missing member at S_VISIBILITY |
| Preparation probe | 0 for both emitted Core modes and six Reference rows after the binding shapes were pinned from the provider plans |
| Corrected focused run | 0, nine methods, 24.923 s, including both plans, S_ENTRY refusals, both call modes, Core admission, and selection contracts |
| Reference | 0, twelve observations (six histories across inline and shared) |
| Native | 0, 18 commands and 36 observations through inline/shared O0, O2, and ASan+UBSan |
| Cleanup | Six native hosts retired, 1294336 allocated bytes |

The frozen fixture is at `71484d147`. The tested Source, facade and test files
are recorded at `4b4ff06ac` and the existing tools were built from `bc6e03264`. The
standalone Source run command exits 2 for this provider-linked application;
the supported path emits Core through the public export command. Probes
request no allocation: every history spends exactly the initial backing
attempt except the growth history, which spends a second attempt on its
rehash. An independent hand derivation of every tuple, hash placement
and attempt count was performed without access to the frozen expectations and
matched exactly, twice: once before the sixth history was added and once
against the frozen set. These finite tests do not broaden provider authority or
establish database parity.

## Placement correction (2026-11-23)

The collision-dependent rows were frozen before `dc691c7e8` switched word
keys to Fibonacci hashing (word digest `key *% 11400714819323198485`, home
bucket = high log2(capacity) bits of the product). Their histories still pass
at the current revision, but the wrapped-chain and slot-adjacency claims
describe the old placement: keys 12 and 27 no longer share home bucket 7
(they now land in distinct buckets 3 and 5), so `wrapped-chain-membership` no
longer probes a displaced resident, and the sixth history's "successor slot
is vacant, so the successor probe hits by ordinary probing and no backshift
move occurs" observation was derived from the old slot layout and may not
describe the current one. Membership semantics are placement-independent and
remain covered. Current-placement collision coverage lives in the
entry-procedure packet's new rows (`fibonacci-wrap-home-remove`,
`fibonacci-wrap-upsert-in-place`, `fibonacci-wrap-displaced-remove` in
[../hashmap-remove-entry/CASES.json](../hashmap-remove-entry/CASES.json)),
which use keys 8, 16 and 21 sharing home bucket 7 under the Fibonacci
placement.

The [Fibonacci case](FIBONACCI-CASES.json) inserts keys 8 and 16 in that
order, then checks both hits and an absent key. The independent result is
`[0, 2, 1, 0]` with one initial allocation attempt. The
[current-provider probe](../hashmap-remove-entry/QUALIFIED.md#placement-correction-2026-11-23)
verifies their wrap before the public facade's inline and shared replays.
