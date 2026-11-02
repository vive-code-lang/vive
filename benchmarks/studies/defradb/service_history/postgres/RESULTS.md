# PostgreSQL HAVING on Xeon

The frozen Core compilers performed similarly on the long HAVING predicate. A historical Rust lowering that scans 32 bytes at a time was substantially faster. Moving that one private worker between real server builds reproduced the difference. These measurements used an Intel Xeon Platinum 8573C, Rust 1.99.1, Clang 18.1.3 and the same public Rust76 application. [Raw observations](qualification-linux.json.gz)

Each cell gives the median within-block latency ratio for two independent seeds. A ratio above 1 means the numerator took longer. The splitter uses the original 4,096-byte nested-hit shape. The encoder and SQL server use the original aggregate over the 4,102-byte field name.

| Timed work | Frozen post / frozen pre | Frozen post / historical selected |
| --- | --- | --- |
| Delimiter scan, host-native Rust | 0.990, 0.996 | 24.67, 24.79 |
| Encode 32 documents into PostgreSQL rows | 0.999, 1.003 | 2.62, 2.59 |
| Execute SQL and fetch four-group results over loopback | 0.993, 0.991 | 1.136, 1.127 |

On the nested splitter shape, post also took 1.39–1.40× the Clang++ control. On a flat 4,096-byte miss, post took about 0.40× Clang++ because it can skip bytes that cannot start a delimiter. The independent corpus passed 28,000 cases, with 12,847 splits and 15,153 misses. The complete encoder checked 18 PostgreSQL protocol rows byte-for-byte. Each full SQL seed measured 10,800 requests after checking all six answers and ten persisted document IDs. The default 72-request study took 0.669 seconds with prepared products.

## The private scan accounts for the long-input gap

At frozen post, the checked optimizer identifies the scan in `next_event` at PC 1. It has one rejection at PC 8, which is also the finish target. The cursor is slot 5, the loaded byte is slot 6, and the short-read target is PC 10. The rejection is nonterminal because the caller needs the first event's offset. Rust lowering selects a scalar first-match iterator for this plan. Its block-mask prefix currently serves scans with distinct rejection targets. [Checked-plan probe](source/scan_plan.lean) [Frozen Rust lowering](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/Vive/Core/Rust.lean#L546-L582)

The historical selected worker compares byte lanes for `(`, `)`, and the runtime delimiter lead. Its native loop uses byte comparisons and finds the first set mask bit. The previous historical worker widened lanes for the runtime comparison. On generic x86-64, the marked 4,096-byte call used 57,648 guest instructions with either frozen issuer, 16,123 with the previous historical worker and 3,069 with the selected worker. The native selected prefix contains `vpcmpeqb` and `tzcnt`. [Original selected Rust](source/selected.rs)

The next table gives separate per-arm medians. Each pair is the first and second seed. The crossings replace only the private scanner and preserve the remainder of the issued Rust module.

| Timed work | Frozen post | Post with selected scan | Historical selected | Selected with post scan |
| --- | --- | --- | --- | --- |
| Nested splitter, ns | 3,287 / 3,262 | 134 / 134 | 134 / 133 | 3,337 / 3,304 |
| Long grouped response, µs | 1,288 / 1,278 | 494 / 496 | 496 / 495 | 1,294 / 1,287 |
| Long loopback SQL, µs | 609 / 607 | 540 / 540 | 541 / 540 | 607 / 608 |

The two causal SQL cohorts measured another 4,320 requests each. The generic marked post program with the selected scanner used 3,071 guest instructions. Putting the post scanner in the selected program restored the original 57,648. The Rust lowering work is tracked in issue #181. [Reproduction commands](README.md) [Issue #181](https://github.com/vive-code-lang/vive/issues/181)

## Short-input placement

With the ordinary release layout, post took 1.055–1.099× pre on a three-byte nested hit and 1.074–1.097× on a three-byte nested-spaces input. The private scan is byte-identical in both frozen issuers. The public entry changed two byte reads from a fallible slice operation to direct indexing. Crossing the complete public entry exchanged the timings. Marked generic instruction counts stayed at 345.5 and 189.5 per call respectively, including the individual read-site crossings.

Both programs were then compiled at eight matched function addresses modulo 128. All 32 ELF placements were verified before timing. Across the eight native placements, post/pre was 1.000 and 1.006 on the nested hit and 0.981 and 0.995 on nested spaces. The generic placement medians also stayed within 1.5% of parity. The original short-input clock difference was sensitive to object layout. [Placement receiver](layouts.py)
