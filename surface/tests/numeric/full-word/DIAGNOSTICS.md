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
