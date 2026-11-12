# Independent CRC input freeze

The sixteen lawful/window rows in `CASES.json` were fixed before the Surface
algorithm. Thirteen successful checksums come from CPython 3.12.7 and zlib 1.3.1
(compile and runtime); `ORACLE.json` preserves the selected bytes and decimal/hex
answers. No Vive target produced these answers. The three invalid windows are
manual bounds decisions, not Python slicing results. The local oracle call is
`zlib.crc32(selected_bytes, 0)`; it is a library comparison, not handwritten math.

The standard `123456789` row is `0xcbf43926`. Empty valid views yield successful
`Reply.Ok(0)` (tag 1); the two separately scripted ordinary provider refusals
yield successful `Reply.Err` (tag 0, padded payload 0). Invalid windows trap and
publish neither output. Fault and malformed provider payloads remain unrun.

`direct-core.vive` uses the existing optimized Core CRC library, preserving its
actual update convention: initialize internal state to `0xffffffff`, update the
selected bytes, then xor `0xffffffff`. Its window validates endpoints before
forming the checked offset/length view. The refusal Core controls exercise only
the explicitly named provider, not CRC stdlib parity. All provider/stdlib Git
pins are in `CASES.json`; actual executable provenance remains a runtime gate.

`entry-contract.vive` is an interface-only Source fixture, not the algorithm.
Its initial d72d2f5 comment used Core `#` syntax; the full input freeze corrects
only that comment to Surface `//` and parser-checks the declaration contract.
No Source algorithm is authored by the independent data author. The algorithm
agent receives these signatures and the selected contract, not expected values.
Both requested helper-lowering modes may use the same checked frame route and
are not two independent algorithms. Native output-pointer activity requires a
fresh review of the actual public export before constructing its observer.

References: [Python zlib](https://docs.python.org/3/library/zlib.html#zlib.crc32)
and [RFC 1952 appendix 8](https://www.rfc-editor.org/rfc/rfc1952.txt). No appendix
implementation was copied. CRC is not an authentication or cryptographic claim.
