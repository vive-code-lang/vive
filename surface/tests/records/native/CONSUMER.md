# Independent caller intent

Root supplies actual generated value-root header paths, symbols and payload
member names after reviewing the canonical native layout plan. Bare word-pointer
exports may have no Core-generated header. Their separate test-only caller
declarations must be authored from the reviewed word-count contract and forced
into compilation of the actual emitted C, so incompatible prototypes fail.
Do not describe those test declarations as generated product headers. Value-root
consumers include the actual Core-generated header; neither route uses function
pointer casts or an application-record C struct.

First compare the produced logical path/type/order mapping with independently
authored LAYOUT.json. Only then associate each position with its actual generated
C formal/result member. Do not infer the expected field paths or numerical values
from the emitted C or copy an emitter-derived expected result into the consumer.

Call each of the17 CASES in dynamic uint64 words. Check every declared leaf
separately in its frozen order, including repeated Pair positions, Bool words,
unequal input/output widths, zero-valued singleton leaf and exact UINT64_MAX.
Canonical large decimal strings in the packet decode to exact uint64 integers;
never pass them through floating point or accept a rounded JSON number.

Pointer-root callers initialize each independent result word to its distinct
sentinel. On false every sentinel must survive, including all five destinations
for the late-result guard trap. On true each word equals the manual flat result.
The separate null/alias output-place misuse plans preserve surviving caller words.

For existing Core value-root callers, include the actual generated transport
carrier header and check its declared ok/member fields. False returns have all
payload members zero; true returns contain the frozen flat result. Do not impose
pointer sentinels on this value-root form. Never compare C struct padding bytes,
assume a packed layout or expose the generated transport carrier as a Source
application record ABI. Its existing ok status is not a logical record tag.

Root owns actual C artifacts and route qualification. This file is an independent
consumer contract, not an executed consumer, generated header or native receipt.
