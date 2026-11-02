# Regolith split-key ordering

On 7,755 captured Rust76 storage-key comparisons, post-unification Vive took 1.458× / 1.488× as long as the original Rust method in two independent runs. The complete Clang++ control gave 1.262× / 1.253× for the same Vive comparison. On the separately captured 8,185 constituent byte comparisons, the safe Rust emitter took 2.244× / 2.231× as long as Rust slice comparison and 1.111× / 1.080× as long as pre-unification Vive.

The complete Rust roles run the production `compare_internal_split` method inside a release-LTO Regolith test image. It compares user keys, then compares the nine-byte trailers on a tie. The full tape has 434 user-key ties. The constituent tape independently records 7,751 user-key and 434 trailer comparisons. Every measured child checks every returned ordering. The whole Rust images also pass the twelve original internal-key tests and the registered storage write, flush, reopen and read round trip.

## Original instruction counts

All 28 original Callgrind results reproduced in both process orders. Four new matched arms per receiver add 24 pre/post and baseline marks. The complete Clang++ control uses the standard three-way lexicographic algorithm in a standalone caller. The C-frame controls use the same checked entry and output frame. The direct constituent controls use the same predecoded slices. The crate and direct Rust callers use Rust 1.95, the historical C-frame Rust control uses Rust 1.97.1, and the Clang++ controls use Clang 18 on a Xeon Platinum 8573C.

| Treatment | 7,755 full keys | 8,185 direct comparisons | 8,185 C-frame comparisons |
| --- | ---: | ---: | ---: |
| Rust | 589,600 | 359,462 | 842,379 |
| Clang++ | 624,467 | 472,318 | 906,557 |
| Vive before | 752,048 | 582,280 | 774,976 |
| Vive after | 767,217 | 598,550 | 774,976 |
| Historical selected | 582,598 | 352,414 | 720,238 |

The other original direct Rust treatments used 582,280 instructions for the held implementation, 374,381 for the tail implementation, 352,414 for the short-word form and 405,033 for each short-slice and short-array form. The manual C-frame short-word control matched the selected emitter at 720,238. The historical held and selected C and Rust emissions all byte-matched their recovered originals.

## Paired elapsed results

Each child warms the complete operand tape once, measures one full pass, then validates all outputs. Four-arm runs use sixteen balanced blocks on one physical core with its sibling idle. Each table cell gives the paired median for seed 20261102 followed by seed 20261103. Ratios above one mean the after compiler took longer.

| Measured operation | After / before | After / Rust | After / Clang++ |
| --- | ---: | ---: | ---: |
| Complete Regolith split key | 1.123× / 1.104× | 1.458× / 1.488× | 1.262× / 1.253× |
| Direct constituent slices | 1.111× / 1.080× | 2.244× / 2.231× | 1.825× / 1.839× |
| Checked C frame | 1.002× / 1.007× | 1.233× / 1.268× | 1.226× / 1.206× |

## Safe Rust load forms

The frozen checked procedure bodies are identical. The before frontend requires a literal `import storage` header and the after frontend rejects that header. The generated Rust units differ on the two eight-byte loads and the two scalar tail loads. Replacing each pair independently keeps the caller, operands and compiler fixed.

| Eight-byte load | Scalar load | Guest instructions |
| --- | --- | ---: |
| Fallible | Fallible | 582,280 |
| Direct | Direct | 598,550 |
| Fallible | Direct | 637,448 |
| Direct | Fallible | 549,248 |

With the direct eight-byte loads, changing the scalar tail back to its fallible form saves 49,302 instructions. With fallible scalar loads, the direct eight-byte form saves 33,032. Together the two changes add 16,270 instructions. The elapsed intervals for the two individual changes overlap in at least one seed. The complete before/after comparison separates in both seeds.

The historical short-word direct treatment took 0.732× / 0.773× as long as its held predecessor and 1.526× / 1.538× as long as native Rust. Through the checked C frame the selected treatment took 0.891× / 0.907× as long as held, 1.164× / 1.167× as long as Rust and 1.110× / 1.127× as long as Clang++. These runs keep the original C-frame and direct caller costs separate.

## Build and replay

The source-built stripped and symbolized test programs have identical complete `.text` sections within each original role. The original/fresh section sizes are 10,977,474/10,977,490 bytes for stock and 10,966,338/10,966,354 for selected. The 47 production package, source and feature selections match. The recovered test command and the new command have the same 17 other direct Cargo artifact names and different test-only Criterion artifacts.

The prepared defaults take 0.91 s for the complete crate, 0.87 s for the C frame, 0.78 s for direct slices. Cold preparation builds the pinned Core issuers and genuine release-LTO test images. The normal commands expose original counts, pre/post controls, individual load substitutions and paired elapsed observations. [Run the studies](../../studies/defradb/regolith_order/README.md) · [Inspect all paired samples and measurements](../../studies/defradb/regolith_order/qualification-linux.json.gz)

The earlier full-length DocID investigation uses 40-byte identifiers. These captured storage constituents have lengths 9, 12 and 21. [Full-length DocID investigation](https://github.com/vive-code-lang/vive/issues/86)
