# Checked scalar and borrowed-string append

A string can start empty or with a requested capacity. Geometric reserve and exact reserve both measure additional space in bytes and retain the original string on refusal. A private `Utf8Scalar` admits Unicode scalar values. String push encodes it into one to four bytes and secures capacity before writing. A borrowed substring carries its source string, byte positions and character boundaries. Appending it copies a leading fragment, complete words and a trailing fragment, then updates the destination length. [Scalar](../../std/utf8_scalar.vive) · [String](../../std/utf8.vive) · [Borrowed view](../../std/utf8_view.vive) · [Copy implementation](../../std/packed_bytes.vive)

Rust's actual `char::from_u32` and `String::push` produced the reference encoding for 1,114,115 inputs. The optimized and fatal-sanitizer builds accepted the same 1,112,064 Unicode scalars and emitted the same bytes. Invalid values include the surrogate range and out-of-range 64-bit words. Forging a private scalar and using the destination itself as the borrowed append source fail in checking, Reference and native export. [Caller](workload.vive) · [Rust oracle](stock.rs)

The append and reserve receiver compared 9,164 ordinary histories and 2,153 injected allocation failures. It checks the entire destination, its capacity, and the surviving source view. There were 855 setup refusals. Of the remaining histories, 8,697 retained their backing and 1,765 grew it. All 6,931 refused operations reaching the edit retained the original address, physical size and allocation ordinal. The interpreter matched 123 complete output frames. Rust uses its normal string methods with controlled refusals at the corresponding physical word-allocation sites. [Allocator observer](native.c) · [Receiver](check.py) · [Reference](Reference.lean)

The proof shows that the two fragments and whole-word section cover exactly the requested count. For all eight source offsets, combining two adjacent source words produces exactly the required eight-byte window. [Proof](PackedCopy.lean)

## Borrowed append costs

Each Callgrind region covers one operation and its final public length and capacity reads. Construction, result copying, and destruction are outside the region. Each arm checks the complete output. The 65,536-byte input is ASCII. Aligned cases append the complete string. Unaligned cases start at source byte 1 and destination byte 3 and omit the last source byte. The table compares the earlier per-word public checks, the range implementation and Rust 1.88. [Vive workload](measure.vive) · [Rust workload](measure.rs) · [Driver](profile.py)

| Operation | Earlier Vive | Checked range | Rust |
|---|---:|---:|---:|
| Aligned, reserved | 426,055 | 90,210 | 65,553 |
| Aligned, growing | 491,856 | 156,015 | 65,834 |
| Unaligned, reserved | 811,085 | 131,282 | 65,552 |
| Unaligned, growing | 877,037 | 197,238 | 65,812 |

A reserved ASCII scalar push used 98 Vive / 36 Rust instructions. A reserved U+10FFFF push used 174 / 59. A reserve already covered by existing capacity used 37 / 27. Growing from eight to 4,096 bytes used 4,526 / 286. This implementation used a packed-word owner that zeroed new capacity on growth. All 46 earlier owned-text and raw-validator instruction cases retained their previous counts.

## Reserving space without initializing it

The byte vector now keeps its logical byte length and capacity over a checked word buffer. Its initialized prefix may include words retained by a previous truncate. An append overwrites the part that is already initialized and extends the buffer into reserved space. No operation reads uninitialized words. The Lean proof establishes where the two portions meet and that both fit the reservation. [Byte vector](../../std/byte_vector.vive) · [Proof](PackedCopy.lean)

The expanded suite matched Rust on 17,732 ordinary histories, including 8,568 truncate-and-append histories, and 4,977 histories with an injected allocation failure. Optimized and fatal-sanitizer builds checked every byte, capacity and allocation attempt. The interpreter matched 257 complete frames. All 10,642 refused edits that reached the observer retained the address, physical size and allocation ordinal. The consuming-transfer suite still matched all 16,887 histories and both native arms matched the separate 1,362,076-entry UTF-8 corpus. [Caller](workload.vive) · [Rust oracle](stock.rs) · [Ownership receiver](check.py)

| Operation | Earlier checked range | Checked word buffer | Rust |
|---|---:|---:|---:|
| 65,536-byte aligned append, reserved | 90,210 | 65,682 | 65,553 |
| 65,536-byte aligned append, growing | 156,015 | 65,918 | 65,828 |
| Unaligned append, reserved | 131,282 | 16,336 | 65,552 |
| Unaligned append, growing | 197,238 | 16,723 | 65,806 |
| Reserve from 8 to 4,096 bytes | 4,526 | 410 | 280 |
| Reserved ASCII scalar push | 98 | 103 | 37 |
| Reserved U+10FFFF push | 174 | 182 | 59 |

These are Callgrind guest instructions. The benchmark checks the complete expected bytes, untouched output suffix, length and capacity after the measured operation. For a 65,528-byte append, all eight equal source/destination offsets used 65,685–65,790 instructions. The other 56 offset pairs used 16,223–16,331. Rust used 65,545–65,552 across the matrix. The shifted loop compiled to AVX2 shifts and stores. Run the driver with `--alignments` for the full matrix. [Driver](profile.py) · [Complete-output control](measure.rs)

The 65,536-byte owned UTF-8 validation counts stayed at 67,656 for ASCII and 385,072 for repeated two-byte scalars. Mixed text rose from 1,318,979 to 1,351,747. Rust used 28,736, 688,179 and 704,563 respectively. The borrowed raw scanner kept its previous counts. [Owned and raw validation workloads](../utf8-owned-bytes/README.md)

## Split and literal edges

An owning string can split a suffix into a new string at a UTF-8 boundary. The original keeps its backing and capacity. An invalid cut or a refused allocation leaves it intact. Rust 1.88 and the optimized/fatal native builds agreed on 12,966 ordinary and 2,833 allocation-denial cases. The suite observed 9,708 nonempty suffix allocations distinct from the original. The interpreter matched 112 complete frames with both strings' capacities, lengths and bytes. [Split workload](split.vive) · [Rust oracle](split.rs) · [Allocation observer](split_observer.c)

Literal prefix and suffix checks accept borrowed string views. Stripping a match returns a view tied to the original text. At `d8a1d71d`, all four methods agreed with Rust on 9,964 ordinary and 4,395 allocation-denial histories. These include all 64 alignment pairs and mismatches around 128- and 256-byte boundaries. Of the completed frames, 5,012 returned a match and 4,508 returned an absent strip. The interpreter matched 119 complete frames. All three entry points rejected giving the stripped view to the pattern's owner. [Literal workload](literal.vive) · [Rust oracle](literal.rs) · [Wrong-owner caller](literal-wrong-owner.vive)

## Shared word equality

The middle of an aligned byte comparison uses two shared slices of initialized words. Both views can belong to the same owner and may overlap. The Core checker admits only word elements and keeps both loans live. After comparison, even an empty view still prevents a buffer reservation until the view is released. The native renderer uses the length of each checked descriptor and returns before reading an empty range. The reference frame theorem preserves allocator memory and every slot other than the result. The packed-word proof relates word equality to all eight logical bytes. [Direct nested-view caller](word_equal.vive) · [Reference frame](WordEqual.lean) · [Packed-word proofs](PackedCopy.lean)

At `9dc5b7a9`, the Rust 1.88 oracle and both native builds agreed on 14,884 ordinary histories and 1,431 denied allocations. The interpreter checked 194 of them. All three compiler entry points rejected float slices and mutation of a still-borrowed owner after comparison. [Rust oracle](word_equal.rs) · [Allocation and result checks](check_word_equal.py)

For an equal 65,536-byte prefix, the grouped library loop took 31,498 instructions at `47d56afb`. Checked aligned equality took 8,940 at `d8a1d71d`, against 8,758 in Rust. With different byte alignments it took 49,584 against 8,763. Splitting a 65,536-byte string at zero took 65,891 against 65,813. All 35 result frames agreed. The counts cover the named operation; input preparation and result copying are outside the measured interval. [Workload and method](profile_edges.py)
