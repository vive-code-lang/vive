# Owning octet storage

`OctetText` validates UTF-8 and owns a contiguous `buffer<u8>`. Its checked string range returns a shared `slice<u8>` into that allocation. The split endpoints are byte offsets into the original owner, and an empty slice still keeps the owner borrowed. This benchmark exercises a candidate representation for the library. The public `Utf8String` still used packed words when this prototype was measured, including at `6f5511d9`. [Checked consumer](text.vive) · [Rust comparison](check.py)

The normal issuer at `22cb32b56` compiled the original consumer at `d207d3b11`. All 6,782 Rust comparisons agreed, including 118 injected allocation failures and 478 Reference frames. An independent native observer inspected 1,619 slices, including 322 empty slices. Each nonempty view started at the owner base plus the checked offset. Its stride and capacity were in physical bytes. The test covered all 256 octets. [Native observer](observer.h) · [Reference replay](../../tests/integration/ReferenceCases.lean)

The append consumer at `954e6dd43` uses the ordinary checked buffer extension from a typed slice. It matched Rust 1.88 on 18 append cases and all 64 source and destination alignment pairs. The marked 64 KiB shifted copy used 65,565 guest instructions against Rust's 65,552 with reserved capacity, and 65,972 against 65,806 with growth. [Append operation](measure.vive) · [Marked Rust comparison](profile_append.py)

The table gives median nanoseconds per 64 KiB append on Xeon Platinum 8573C core 36 with sibling 37 parked. The two numbers in each cell correspond to the two link layouts in their scheduled order. Both programs constructed fresh strings outside the marker and read the public length and capacity inside it. Clang++ 18.1.3 used the original `std::string` binaries. The eight cells each accepted eight counterbalanced pairs. Across 134 attempts the accepted subjects ran with at least 0.99765 CPU time per unit of wall time and zero sibling ticks.

| Append | Owning octet Vive (ns) | Clang++ (ns) | Earlier packed Vive (ns) |
|---|---:|---:|---:|
| Aligned, reserved | 1,514 / 1,516 | 1,623 / 1,629 | 1,553 / 1,553 |
| Aligned, grow | 1,683 / 1,641 | 1,773 / 1,788 | 1,743 / 1,754 |
| Shifted, reserved | 1,547 / 1,551 | 1,632 / 1,629 | 2,301 / 2,292 |
| Shifted, grow | 1,742 / 1,659 | 1,806 / 1,762 | 2,738 / 2,736 |

The earlier packed Vive column comes from its own 64-pair run at `73d7c7866` on the same core. Shifted inputs copy 65,534 bytes starting one byte into the source, with a three-byte destination prefix. All arms checked the full resulting bytes, capacity and poison suffix outside the marker.

## Octets as collection keys

[The collection example](collections.vive) builds both maps from bytes and their positions. Its `Lookup` family borrows a key, reads the value through a scoped loan and returns `word.max` for a miss. After the queries, `btree_pop_first` transfers each remaining pair in ascending key order. The output records both insert flags, both query results and the sorted pairs.

The compiler derives ordinary hash, equality and unsigned ordering for `u8`. The leaf recipes widen the octet to its word value and reuse the existing structural-key functions. Hashing a borrowed key uses the same state and finalization. A `HashMap<u8, word>` and a `BTreeMap<u8, word>` agreed with Rust 1.88 on 67,883 complete histories, including all 65,536 ordered pairs of octets. The traces compare both insertion results, borrowed hits and misses, the entire ordered removal sequence, and untouched output bytes. All 135 sampled Reference frames matched. [Vive collection consumer](collections.vive) · [Rust comparison](check_collections.py)

The whole-history Callgrind marker includes map construction, inserts, queries, ordered removal, output writes and destruction. The stock Rust map uses the same word hash and the same input counts as Vive. Both programs write to a caller-owned output slice. Input generation and full byte comparison happen outside the marker. Counts are guest instructions from the `totals` record and agree with Callgrind's collected event count. [Matched benchmark](profile_collections.py)

| Input | Vive instructions | Rust instructions |
|---|---:|---:|
| Empty, four misses | 3,077 | 399 |
| 16 ascending keys | 14,389 | 16,562 |
| All 256 keys ascending | 253,961 | 241,353 |
| All 256 keys descending | 305,566 | 224,021 |
| All 256 keys permuted | 306,930 | 244,329 |
| 1,024 inserts across 256 keys | 723,018 | 491,139 |
| 4,096 inserts across eight keys | 934,779 | 731,655 |

The gap changes with insertion order and duplicates. The whole history does not separate hash probing, tree insertion, removal and construction.

The combined compiler at `e1b33184` preserves the published scalar-sharing boundary. The Lean statement `joinedScalarElement_iff` names word, binary32 and binary64 exactly. It prints only `propext`. On that issuer both joined octet readers were refused by the checker, Reference and native export. The ordinary joined word-vector example returned 0, 1, 2 and 3 in Reference, Clang O3 and the fatal sanitizer build. [Joined octet cell](joined-ref.vive) · [Joined octet slice](joined-slice.vive) · [Shared element admission](../../Vive/Core/Parallel.lean)

## Searching the original octets

`slice.read` reads one of the eleven existing byte layouts from a shared `slice<u8>`. The index is relative to the slice. A field that would cross either end takes the refusal edge. `slice.find_byte` and `slice.rfind_byte` search the same borrowed allocation and take the refusal edge when the octet is absent. The checker requires an actual `u8` needle. [Independent Rust field and search replay](check_fields.py) · [Checked string subrange](../../spec/examples/utf8-octet-search.vive)

The existing `Utf8String` at `a669c13c`, using ordinary compiler `e1b33184`, took 1,504 and 1,510 ns to append 64 KiB from a shifted source into reserved space. The matched Clang++ `std::string` medians were 1,631 and 1,639 ns. Growth took 1,642/1,856 ns in Vive and 1,751/1,818 ns in Clang++. These are two link layouts on Xeon Platinum 8573C, with eight admitted pairs per cell. The earlier `OctetText` table measures a separate program.

On `0ee5cebe` and compiler `3120fa8c`, the 64 KiB late and absent two-byte full split took 7,242 and 7,069 marked guest instructions. The scalar contiguous baseline took 393,609 and 393,474. In the dense one-byte case Vive took 884,953, compared with 876,757 for the published packed short-pattern study and 893,178 for Rust. The program compares the full output separately from the marked traversal. [Measurement and stock controls](../utf8-mutate/profile_search.py)

### Comparison with the published packed string

The ordinary compiler and original-byte library at `b6a4c8ce` ran the same 118 marked operations as the packed string at `525e9b8c`. Both arms produced every Rust 1.88 result frame. The table counts guest instructions for the marked operation. Each program checks the full output separately. String construction and destruction are outside the marker.

| Operation | Packed Vive | Original bytes | Rust 1.88 |
| --- | ---: | ---: | ---: |
| 64 KiB forward find, late pair | 14,300 | 6,893 | 360,725 |
| 64 KiB forward find, absent pair | 14,288 | 6,870 | 360,690 |
| 64 KiB reverse find, absent pair | 15,025 | 8,917 | 393,455 |
| 64 KiB split, late pair | 14,625 | 7,242 | 360,834 |
| 64 KiB split, absent pair | 14,466 | 7,069 | 360,739 |
| 8 KiB split, dense single byte | 876,757 | 884,953 | 893,178 |
| 8 KiB split, overlapping three-byte pattern | 452,860 | 354,701 | 338,296 |

The reverse primitive searches bounded two-KiB blocks. A search with no matching byte returns through the reference model’s ordinary refusal edge. The extended corpus compared 29,772 nested-slice searches with Rust, including 25,272 misses, and checked 324 full Reference frames. Both directions stayed within subranges cut through block boundaries. The original-byte library also reproduced 60,133 split histories, 21,163 match histories and 89,282 ASCII whitespace histories. [Typed search and Rust control](check_fields.py)

The earlier growing-block trial measured 8,168 instructions for the reverse miss but increased the dense split to 917,730. Keeping the fixed bound preserves the 884,953-instruction dense case. The previously published append timings above use their recorded string and compiler revisions.

## Replay the octet view checks

The runner saves the Rust answers, native traces and sampled Reference inputs. Read `qualification.json` in the output directory for the slice counts and rejection diagnostics. From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run the probe.

```sh
python3 bench/owned-octets/check.py "$PWD" "$(mktemp -d)/owned-octets"
```
