# Compiler cost of eight literal loop calls

The original compiler marked four of the N64 decoder’s eight lane calls. This study reissues the same unrolled decoder, its factored source, the DefraDB HTTP parser and CBOR genesis writer, and a resource caller with the original parent and selected compiler. The same inputs run on both sides of Core unification.

| Whole compiler process | Original parent Ir | Original selected Ir | Pre-unification Ir | Post-unification Ir |
|---|---:|---:|---:|---:|
| unrolled | 46,876,897 | 46,983,262.5 | 58,232,484.5 | 88,282,729 |
| factored | 50,934,068.5 | 50,995,711 | 62,744,082 | 98,982,987 |
| http | 63,657,980 | 63,922,372 | 65,601,561 | 105,541,577.5 |
| cbor | 59,472,979 | 59,560,677 | 61,126,357.5 | 85,663,350 |
| resource | 8,435,518.5 | 8,433,736.5 | 8,648,194.5 | 9,513,983 |

Each cell is the median of two whole-process Valgrind Callgrind instruction counts in ABBA order. The post-unification optimizer runs once per export. Its inclusive cost is 17.24 million instructions on unrolled N64, 21.01 million on factored N64 and 33.51 million on the HTTP parser. Their access-bounds passes account for 1.13, 3.90 and 7.66 million respectively. The profile reports overlapping caller and callee costs separately. [Checked optimizer compiler cost](https://github.com/vive-code-lang/vive/issues/88)

The two historical compilers agree on admission and diagnostics for all 1,281 requests from 436 public port programs. They admit 954 and refuse 327. The 25 changed C units shrink aggregate Clang 18.1.3 `-O2` text by 1,797 bytes. Four objects are identical, five grow, fifteen shrink and five retain their text extent. Clang `-Os` and GCC `-O2` each emit 25 identical object pairs. The original wider HTTP-header policy increases `.text` from 947 to 1,411 bytes and a successful JSON header from 1,221 to 1,454 instructions. All seven header histories preserve their status, length and 512 output bytes.

Restoring the pre-unification disjoint-copy guard in the post-unification C unit makes the complete Clang `-O2` text section byte-identical to pre-unification. CBOR goes from 5,522 to 5,751 bytes and returns to 5,522. HTTP response goes from 1,322 to 1,468 and returns to 1,322. The same repair restores all seven original CBOR worker counts, including 1,861 to 1,942 and back to 1,861 for a one-field genesis write. All five products preserve 512 output bytes and 128 scratch bytes on every CBOR history. They agree on all 140 HTTP calls, including 33 accepted responses. [Disjoint-copy lowering](https://github.com/vive-code-lang/vive/issues/87)

The default unrolled compiler comparison took 5.75 seconds on a prepared Xeon 8573C. The check-only selection took 0.36 seconds. See the [replay commands](../../../../studies/core/literal_calls/README.md) and [per-process counts, source census and native controls](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-literal-loop-call-exports.json.gz).
