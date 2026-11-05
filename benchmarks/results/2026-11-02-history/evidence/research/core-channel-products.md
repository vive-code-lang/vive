# Capacity-one channel footprints

Five Linux studies reproduced **100 original byte values and all eight stripped-image equality witnesses**. They cover 28 physical product rows, eight generated-C field treatments and the data provider's internal queue layout. Each warm historical default took 0.60–4.15 seconds on one Xeon Platinum 8573C core. Clang was Ubuntu 18.1.3 and GCC was 13.3.0. [Raw product, placement and correctness receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-channel-products.json.gz) · [Run the five studies](../../../../studies/core/channel_footprints/README.md)

## Two-word sessions

Object text in bytes is shown as typed / erased. The generated relocatable object and stripped executable are measured separately. The historical files, linked text and all current product values are in the raw receipt.

| Library source | Clang mode | Original issuer | Before unification | After unification |
| --- | --- | ---: | ---: | ---: |
| Owned session, `6a02edfb` | O3 | 973 / 845 | 829 / 829 | 828 / 828 |
| Owned session, `6a02edfb` | Oz | 1,382 / 1,256 | 1,197 / 1,197 | 1,229 / 1,229 |
| Heterogeneous library's word session, `b7285840` | O3 | 829 / 829 | 829 / 829 | 828 / 828 |
| Heterogeneous library's word session, `b7285840` | Oz | 1,223 / 1,197 | 1,136 / 1,197 | 1,170 / 1,229 |

The original protected compiler was `73bde444`. Projecting the message field directly into its two send wrappers cut the O3 producer from 483 to 355 bytes, accounting for the entire 128-byte typed/erased difference. Sender-only projection preserved all 973 object bytes. At Oz, projecting both fields cut the typed object from 1,382 to 1,287 bytes. Each of the four generated-C variants ran the original 114 checked calls without leaking a backing or leaving a worker unjoined. The original O3 typed/erased difference is gone in both selected unification issuers. [Original field interventions](../../../../../core/bench/concurrency/owned-channel/results/field-projections.tsv)

## Which worker runs on the pthread

The before issuer spawns the source's left worker. The after issuer spawns its right worker. Swapping both workers and their left-only/right-only exits in the same program keeps the operation's five outcomes and matches the sender or receiver placement across issuers. Each two-word arm passed the three direct value histories and the same 114-call resource audit. Each delegated arm passed the original 24 histories, including 21 immediate retries, under both C compilers. [Original emitter](https://github.com/vive-code-lang/vive/blob/b5df8260c36f9208b1617c1a51c9fc84aace0bed/core/Vive/Values/Native/Instructions.lean#L152-L163) · [Unified emitter](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/Vive/Core/Native/Instructions.lean#L166-L184)

| Program and mode | Sender spawned, before → after | Receiver spawned, before → after |
| --- | ---: | ---: |
| Owned two-word session, typed and erased, Clang Oz | 1,197 → 1,165 | 1,229 → 1,229 |
| Later word session, typed, Clang Oz | 1,136 → 1,104 | 1,170 → 1,170 |
| Later word session, erased, Clang Oz | 1,197 → 1,165 | 1,229 → 1,229 |
| Delegated receiver, protocol, GCC Os | 1,451 → 1,460 | 1,409 → 1,415 |
| Delegated receiver, element-only, GCC Os | 1,313 → 1,322 | 1,326 → 1,332 |
| Delegated receiver, either source, Clang Os | 1,052 → 1,051 | 979 → 978 |

With the source order held fixed, the original two-word Oz object rises from 1,197 to 1,229 bytes because the receiver moves to the pthread. Holding the sender placement fixed saves 32 bytes after unification. Holding receiver placement fixed gives the same 1,229 bytes. The lower-size placement differs by program. On the after issuer, the sender saves 64–66 bytes in the word sessions, while the receiver saves 73 bytes in the Clang Os delegated program. [Checked pthread worker placement, issue #257](https://github.com/vive-code-lang/vive/issues/257)

GCC's element-only delegated object grows by 19 bytes with source order fixed. Receiver placement accounts for 13 of those bytes in the before issuer. Holding placement fixed leaves six bytes of growth with the receiver and nine with the sender. GNU `nm` localizes the residual to the `vive_delegate` export. The corresponding joined worker stays at 324 or 237 bytes, and the other retained functions total 291 bytes in all four products. The exact GCC instruction-selection cause of the residual is unresolved. [Named symbols and matched placements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-channel-products.json.gz)

## Delegation and data-only choice

The original `1881f4d78` issuer and `662d51a4d` client reproduced the eight protocol and element-only products across GCC and Clang at O2 and Os. Clang's two sources give byte-identical stripped executables at each optimization level on all three issuers. GCC's two images remain distinct. Across unification, Clang linked text falls from 2,301 to 2,173 bytes at O2 and from 1,927 to 1,853 bytes at Os. The GCC O2 products each save 224 linked bytes. GCC Os saves 36 linked bytes in the protocol form and adds 19 in the element-only form. All stripped files retain their original 14,312–14,480-byte extents. [Original delegated product grid](../../../../../core/bench/concurrency/typed-wire/delegation-size.tsv)

The C data-only client also reproduced both providers at O3 and Oz. Binary choice preserved the 14,432-byte stripped file and 1,053-byte O3 text, while Oz text grew from 923 to 985 bytes. All four products have a 120-byte queue and a 24-byte slot at offset 96. The before and after unification providers give identical measured extents and layouts. Each executable verified that the receiver got the original word backing, length and capacity. [Original choice receipt](../../../../../core/bench/concurrency/wire-choice/results.json)
