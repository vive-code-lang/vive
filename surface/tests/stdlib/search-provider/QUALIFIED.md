# Provider-backed search facade qualification (DRAFT — runtime qualification pending)

Freeze-first draft. The [client](application.vive) and [46 frozen
rows](CASES.json) are frozen before the runtime qualification run; this file
records the preparation probes and stays a placeholder until that run
completes. Per the freeze-first plan for the provider-backed `std.search`
facade adopted at `9d75688d7`.

Forty-six independent [histories](CASES.json) run through the ordinary public
[Source client](application.vive) over host-supplied readonly word roots: the
sixteen reused original search literals (bounds rows through `s.bounds` and
find rows through `s.lower`/`s.upper` beside `s.find`, including the empty
span, duplicate first-equal selection, interior and beyond-end misses and both
unsigned boundary directions) and the eight reused window geometries (child
bounds and child find rows, the empty child through `s.bounds`, the scalar
members and `s.find`, and three refused-geometry rows). The tuple payloads are
fixed per mode; the find tag is the bounds tag inverted with the Ok=0/Err=1
declaration order, and the find pos is the reused frozen lower index in both
arms.

| Check | Actual exit and scope |
| --- | --- |
| Provider plans | pinned lower_bound, upper_bound and binary_search readonly span prototypes with the data:span + key:word formals (pos on ok only for the bounds pair, pos on both exits for binary_search) before the client was authored |
| Preparation probe | 0 for the facade admission, the client admission, `surface/vive api`, both emitted Core modes, 92 SpanReference rows and 184 native observations; every probe matched the hand-derived frozen rows |
| Focused run | pending — blocked on the harness supply adaptation below |
| Reference | probe-level: 92 observations (46 rows across inline and shared) through the word-span harness, exit 0 |
| Native | probe-level: 184 observations (46 rows across inline/shared x GCC O0/O3), exit 0, canary backing intact, sentinel outputs preserved on the three refusals |
| Cleanup | probe products retired from the session temp directory |

The frozen fixture is this packet at the working tree carrying `9d75688d7`;
no packet file is committed yet. The reused histories are pinned at
`c269f2a1382e64b73eafaf39dcb7816d66ac4e86` (blob
`cfbcde6e5dcda6aa434ad9b09762d442d500614a`) and the intermediate window
histories at the reviewed HEAD (blob `6cb8858d1bcd39a62215aeaf529bc4e53fe7ac59`).

Harness gap (recorded, not modified in this packet): the frozen
`surface/tests/cross_layer/word_tape.py` calls `surface/vive check` and
`emit-core-export` without `--core-library`/`--lake`, which now exit 2 with
`S_LIBRARY` for any `std.search` importer. The qualification run must add the
supply flag to those two calls or replay the identical commands directly; the
refusal expectation of the harness already matches the packet's refused rows.

Standalone checking requires `--core-library core/std/search.vive` and a
pinned Lake (see the [packet README](README.md)); no compiler, Core operation,
ABI or review-lock change beyond the committed facade adoption. The sorted
unsigned input precondition applies to the selected span only; no sortedness
proof, native theorem, performance or whole-agent claim is made or implied.
