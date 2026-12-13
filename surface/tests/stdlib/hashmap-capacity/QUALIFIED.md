# Checked word-map capacity management

The [typed client](application.vive) replays these histories with `std.map`.
See the [map controls](../hashmap/README.md) for commands.

## Draft qualification

Six independent [histories](CASES.json) run through the ordinary public
[Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/hashmap-capacity/application.vive). The client is mode-dispatched and keeps one
owned map per mode: mode 0 fills the initial backing exactly and reserves one
more seat, rehashing onto sixteen buckets with contents, values and capacity
verified across the move before a seventh upsert lands without another
allocation; mode 1 reserves past the doubling guard, which refuses before any
allocation and leaves both residents and their values untouched; mode 2 grows
through a seventh insert, removes five residents and shrinks back onto the
eight-bucket floor with a surviving value, an absent key, the post-shrink
length and capacity verified; mode 3 reserves onto sixteen buckets and has the
shrink replacement allocation denied, leaving the grown table, its residents,
their values and its live limit intact; mode 4 issues two shrink requests at
or above the live limit, which Core returns from without allocating; the
final history refuses the initial allocation. The evidence
mask in each tuple is mode-local.

| Check | Actual exit and scope |
| --- | --- |
| Provider plans | pinned map_reserve, map_shrink_to and map_shrink_to_fit singleton Done(0)/Refused(0) edges with retained scalars before the client was authored |
| Preparation probe | 0 for both emitted Core modes and six Reference rows; two derivation corrections were made and recorded during authoring before the verification run |
| Corrected focused run | 0, ten methods, 43.407 s, including the three plans with retained scalars, S_ENTRY refusals, both call modes, Core admission, and per-history allocation attempts |
| Reference | 0, twelve observations (six histories across inline and shared) |
| Native | 0, 18 commands and 36 observations through inline/shared O0, O2, and ASan+UBSan |
| Cleanup | Six native hosts retired, 2265088 allocated bytes |

The frozen fixture is at `46ebb8752`. The tested Source, facade and test files
are recorded at `5611906b7` and the existing tools were built from `bc6e03264`.
The standalone Source run command exits 2 for this provider-linked application;
the supported path emits Core through the public export command. The inline
export shares the membership client's interpreted-checker stack headroom; the
reference subprocess raises a bounded soft limit that handles an infinite
inherited hard limit, and the compiled Core admission and native runs are
unaffected. An independent blind derivation matched every tuple, mask and
attempt count. An intermediate draft exceeded the entry's generated slot
budget and was trimmed before freezing; its refusal-history redesign (the
shrink target must fit the need) is recorded in the freeze commit. These
finite tests do not broaden provider authority or establish database parity.
