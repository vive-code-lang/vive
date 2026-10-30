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

A reserved ASCII scalar push used 98 Vive / 36 Rust instructions. A reserved U+10FFFF push used 174 / 59. A reserve already covered by existing capacity used 37 / 27. Growing from eight to 4,096 bytes used 4,526 / 286. The current packed-word owner zeroes new capacity on growth. All 46 previous owned text and raw-validator instruction cases retained their earlier results.

## Split and literal edges

An owning string can split a suffix into a new string at a UTF-8 boundary. The original keeps its backing and capacity. An invalid cut or a refused allocation leaves it intact. Rust 1.88 and the optimized/fatal native builds agreed on 12,966 ordinary and 2,833 allocation-denial cases. The suite observed 9,708 nonempty suffix allocations distinct from the original. The interpreter matched 112 complete frames with both strings' capacities, lengths and bytes. [Split workload](split.vive) · [Rust oracle](split.rs) · [Allocation observer](split_observer.c)

Literal prefix and suffix checks accept borrowed string views. Stripping a match returns a view tied to the original text. All four methods agree with Rust on 8,156 ordinary and 3,526 allocation-denial cases, including 856 completed same-owner comparisons. The receiver checks both boolean results and every byte of the selected strip result. There were 4,868 matches and 2,844 absent strips among the frames reaching those operations. The interpreter matched 96 complete frames. All three entry points reject giving the stripped view to the pattern's owner. [Literal workload](literal.vive) · [Rust oracle](literal.rs) · [Wrong-owner caller](literal-wrong-owner.vive)
