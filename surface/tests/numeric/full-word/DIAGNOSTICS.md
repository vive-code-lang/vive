# Full-word transport scope and diagnostic adoption

Owner decision before independent full-word case freeze and implementation.
The original contract at `644ae151a` remains byte-identical.

CLI JSON input transport keeps the existing `S_INPUT` diagnostic and exit2 for
invalid/malformed inputs, including refused small numeric strings. Use that same
category for noncanonical/out-of-range large decimal strings and bare unsafe
JSON integers. Decoding must not turn these into generic tool errors. Preserve
other existing inference/type/constant/domain diagnostic categories.

The exact decimal-string wire rule applies to **public Surface tool JSON**:
API/fingerprints, context/editor descriptions, CLI run results and existing source
map data. The current source-map payload has no input-values field; do not invent
one. Internal semantic APIs retain exact integers except where returning an
explicit wire contract, such as the canonical public API/fingerprint.

A standalone artifact built through the existing Core observation emitter still
uses that **Core observation protocol**, including raw JSON word numbers. This
slice changes neither that protocol nor native C/Rust ABI. Surface CLI run parses
Core output exactly, then emits the Surface tool representation. Do not advertise
JavaScript-safe parsing of raw Core artifact output; downstream Core consumers
need an exact parser until a separate Core protocol change is reviewed.

Two older scalar-pipeline forecasts deliberately change in this profile. The
original `domain Big = 0..4294967296;` budget rejection becomes an explicit
positive domain-admission control. The unchanged `return 0 + 4294967296;` in
N=0..10 still refuses, now S_CONSTANT for its out-of-domain value rather than
S_UNSUPPORTED for the older global literal budget. Original forecasts survive
at `abab1ab8e:surface/tests/component/test_scalar_pipeline.py`; no other old
rejection is relaxed. Raw operation-adapter 2^32 refusals remain unchanged.

The nine Source refusal codes frozen in `1428cc0a3` are adopted as written:
over-word domains/literals and negative domains S_UNSUPPORTED; reversed bounds
S_DOMAIN; constant intermediate overflow S_CONSTANT; unanchored local S_INFERENCE;
Bool and distinct nominal domains S_TYPE. The separately retained count-loop
ceiling refuses the full-word endpoint domain with existing S_TYPE from count
validation. This slice does not promote that loop profile.

Private compatibility smokes, before shared integration, identified the same
intentional budget-diagnostic change in borrowed-byte literal fixture
`no-global-wide-integer` (normal and internal profiles). Its unchanged Source
returns4294967296 in N=0..9: still rejected, now S_CONSTANT. Preserve the original
`literal-positions.json` and its S_UNSUPPORTED forecasts; the current harness
records this explicit adoption. This admits no byte/adapter numeric default or
wider physical storage. All other literal-position expectations remain unchanged.
