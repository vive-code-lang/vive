# CRC-32 over checked byte views

A practical composition study after checked shifts1dc9e1d53. This contract
grants no new grammar, Core API, native theorem, performance or token claim.
Reuse the normal standalone owner-free Bytes/count profile and checked helper
windows. Existing Core CRC stdlib provides the optimized control; do not author
a deliberately verbose replacement to manufacture a Source advantage.

## Algorithm and interface

Compute the reflected IEEE CRC-32 used by gzip: internal state/final xor
0xffffffff, reflected polynomial0xedb88320, eight bit steps per byte. See
[RFC1952 appendix8](https://www.rfc-editor.org/rfc/rfc1952.txt). Write original
Surface logic rather than copying the appendix's C implementation. Independent
expected numbers can be frozen with [Python zlib.crc32](https://docs.python.org/3/library/zlib.html#zlib.crc32),
recording the actual local Python/zlib versions before any Source implementation.
These are checksums, not an authentication/hash-security feature.

Declare Crc=0..0xffffffff, Byte=0..255 and Count=0..0xffffffff. Bind the existing
helpers/provider.vive read_size/read_first interfaces to scalar tagged outcomes.
The Source implementation owns the per-byte/per-bit policy: xor an explicit
Crc(byte), right shift by literal1 and conditionally xor the polynomial. All
intermediates fit Crc; no wrapping multiply, hidden bigint or complement is needed.

Expose whole(view input:Bytes)->Reply and
window(view input:Bytes,first:Count,last:Count)->Reply, Reply={Err,Ok(Crc)}.
A private helper implements the algorithm; the window entry passes a checked
half-open input[first..last] view. Read bytes through existing one-byte helper
windows. A lawful provider refusal returns Reply.Err; invalid endpoints or
invalid provider payload domains retain existing traps. Fault remains separate.
Views stay synchronous/read-only/nonescaping, input bytes unchanged. No Source
imports, new roots, resources, host objects or projection groups are introduced.

## Independent qualification

Freeze entry contracts, explicit byte inputs, expected tags/values and optimized
Core wrappers before Source implementation. Cover empty, standard123456789,
zero/high-bit/asymmetric/reordered bytes; whole versus equivalent or offset
windows; empty windows at valid boundaries and reversed/out-of-range windows.
Use a modest cohort; expected library values are independent-oracle controls,
not handwritten mathematics or results derived from Vive. Keep invalid-window
traps separate from ordinary Reply.Err and native output activity.

Use existing core/std/crc32.vive or its portable implementation as the lawful
control, preserving its real initial/final-xor convention. Qualify actual Source
Core admission/Reference/native with unchanged inputs and output sentinels.
Both requested helper-lowering modes can use the same checked Core frame route;
do not count them as independent algorithms. Record exact provider/tool/code
revisions. Scripted provider-refusal/Fault histories need their own explicit
inputs and control; do not infer them from lawful checksum parity.

If the study exposes a compiler/interface gap, retain the first failure, agree
its intended behavior and freeze a focused independent regression before fixing
it. Review both specs; ordinary composition alone keeps the edition/review lock
unchanged. Correctness precedes speed, size and whole-agent cost comparisons.
