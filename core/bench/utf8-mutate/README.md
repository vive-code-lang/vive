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

## Literal substring search

`utf8_search.vive` searches two borrowed UTF-8 views. It provides `find`, `rfind`, `contains`, `split_once` and `rsplit_once` for literal string patterns. One-byte search runs over initialized word groups. Longer patterns first try the appropriate edge, then use a necessary pattern byte to rule out earlier starting positions. The remaining scan uses a Two-Way critical factorization. Reverse search indexes the same bytes in the other direction. The procedures allocate no search table or reversed string. Both split results keep the haystack's exact origin. [Vive implementation](../../std/utf8_search.vive) · [Pinned Rust pattern implementation](https://github.com/rust-lang/rust/blob/1.88.0/library/core/src/str/pattern.rs)

At `ea88a162`, Rust 1.88 and both native builds agreed on 38,592 ordinary and 5,112 allocation-denial histories. The complete frames include both byte indices, the boolean result and all bytes of both split parts. First and last positions differed in 9,868 completed histories. The interpreter replayed 281 complete frames. The range proofs cover reverse indices, factor steps and the lower bound from a required pattern byte. [Rust oracle](search.rs) · [Corpus](check_search.py) · [Range proofs](LiteralSearch.lean)

The following guest instruction counts cover the operation and its scalar result. The same executable checks the full output against Rust outside the marker. All 70 marked frames agreed across Vive, Clang++ 18.1.3 `std::string_view` and Rust 1.88. These counts use the normal Core built at `4cb9dfb4`. [Workload](search_region.vive) · [Clang++ control](search_cpp.cc) · [Shared driver](search_regions.rs) · [Collection script](profile_search.py)

| Operation and input | Vive | Clang++ | Rust |
| --- | ---: | ---: | ---: |
| Find a one-byte match at the end of 65,536 bytes | 14,190 | 6,772 | 983,268 |
| Find a 32-byte match at the end of 65,536 bytes | 14,784 | 6,774 | 33,013 |
| Reverse search for an absent byte in 65,536 bytes | 14,929 | 1,245,217 | 852,172 |
| Find a 127-byte pattern with an absent last byte in 16,384 repeated bytes | 4,725 | 1,219,853 | 493,348 |
| Find a missing 127-byte pattern when both symbols occur in 16,384 alternating bytes | 1,775,803 | 504,288 | 377,156 |

## Projected byte windows

A window over a shared `slice<word>` takes the logical byte length and a checked start/count. Reads use most-significant-byte-first word order. Nested windows retain the original slice. A window can lend only the complete initialized words wholly inside its extent. Leading and trailing bytes remain bounded even when an owner retains nonzero data after its logical end. Prefix comparison uses this rule for partial fragments. Forward and reverse byte search use the same underlying view. [Window](../../std/word_byte_window.vive) · [Search policy](../../std/word_byte_search.vive)

The Rust byte-slice oracle, optimized C and fatal sanitizers agreed on 83,680 nested reads and 9,168 searches. The interpreter replayed 238 and 26 cases, respectively. The checker rejected substitution of a different slice descriptor and early release of the source of an empty window. Lean proved the nested extent, the second word of a straddling read and the per-byte comparison mask in both scan directions. The stable Core issuer is `4cb9dfb4`. [Direct receiver](check_word_window.py) · [Rust oracle](word_window.rs) · [Model and proofs](WordWindow.lean)

### Adjacent bytes in a literal search

The search first checks the edge in the requested direction, then uses the word scan to find a possible first byte. If its neighbor differs, the search can skip to the other byte before testing groups of eight neighboring pairs. Both lane masks describe the same candidate starts. The final group masks off padding, including when both pattern bytes are zero. For longer needles, the first occurrence of a required pair at the Two-Way critical position supplies a lower bound for the full match. [Search implementation](../../std/word_byte_search.vive) · [Index bounds](LiteralSearch.lean)

At `6b0219cd`, the combined `bb4a5909` compiler agreed with Rust 1.88 on 91,964 raw pair searches and 43,704 UTF-8 histories. The interpreter replayed 261 and 281 of these, respectively. All 95 operation outputs matched Rust and Clang++. On 16,384 alternating bytes, a missing 127-byte pattern fell from 1,775,803 to 200,012 instructions forward and from 1,776,207 to 200,519 in reverse. Clang++ took 504,288 and 430,870. The late two-byte match in 65,536 bytes fell from 14,602 to 14,301, against 6,781 for Clang++. An intermediate pair-only scan had taken 696,482. A short reverse one-byte hit rose from 180 to 192. These are marked guest instructions with setup and output verification outside the region. [Rust inputs](search_regions.rs) · [Three-arm measurements](profile_search.py)

At `a6fa16c9`, the same compiler ran the pair search together with the shifted-prefix change from `640b4776`. The latter opens a second immutable source span one word later, so both neighboring words use the same loop index. All 35 edge and 95 search outputs matched. Eight shifted or late-mismatch edge cases saved 2,206 instructions each, and the other 27 counts stayed the same. The shifted prefix took 15,875 versus 8,763 for Clang++. The alternating missing pair took 199,980 forward and 200,487 in reverse. The raw pair and UTF-8 search histories passed again. The complete library tree at `5d139766` is identical. [Shifted word comparison](../../std/byte_vector.vive) · [Edge measurement](profile_edges.py)

The optional byte-mask proof in public `1990e8ba` depended on `Lean.ofReduceBool`. The algebraic pair step inherits the axioms of the single-lane proof. At `5d139766`, with the replacement from `9ec87d7d`, both lane theorems print only `propext`, `Classical.choice` and `Quot.sound`. The packed join, byte equality and grouped comparison at `84195447` print only `propext` and `Quot.sound`. These are optional library proofs. [Lane proofs](WordWindow.lean) · [Packed copy proofs](PackedCopy.lean)

## Borrowed literal match iterators

`matches`, `rmatches`, `match_indices` and `rmatch_indices` iterate nonoverlapping occurrences of a borrowed UTF-8 pattern. The haystack and pattern can come from the same owner. The cursor retains both exact root slots. Each item retains only the haystack, even if the cursor is exhausted or the pattern has been released. An empty pattern visits each scalar boundary once in the requested direction. With a nonempty pattern, the remaining haystack narrows past each match. [Library](../../std/utf8_matches.vive) · [Result after pattern release](../../spec/examples/utf8-match-outlives-pattern.vive)

On the combined `bb4a5909` compiler, Rust 1.88, optimized C and fatal ASan/UBSan agreed on 16,196 ordinary histories and 2,521 allocation-denial histories. The complete output records the selected item's index and bytes, the sequence length and a second attempt after exhaustion. Every possible output rank is compared for the short exhaustive inputs. The interpreter replayed 124 complete frames. The positive ownership example produced 102 in the interpreter and both native modes. The checker, interpreter and C exporter each refused the wrong result owner, reversed root pair and release of an empty pattern with a live cursor. [Cases](check_matches.py) · [Rust iterator oracle](matches.rs)

At `4e96e1fa`, all 18 marked match-index traversals agreed with Rust and Clang++ on every index and length. The timed region traversed the iterator and accumulated a scalar result. A second traversal wrote all indices and lengths for comparison outside the marker. On 8,192 one-byte matches, remembering the pattern byte and testing the current edge reduced forward traversal from 2,253,508 to 753,751 instructions and reverse traversal from 2,374,332 to 770,132. Rust took 917,731 and 966,882, respectively. Clang++ took 606,578 and 352,319. A three-byte overlapping pattern on 8,192 bytes still took 1,585,872 forward, against 171,282 for Clang++ and 344,417 for Rust. [Marked operation](search_region.vive) · [Collector](profile_search.py)

## Borrowed literal split iterators

The seven split methods accept a borrowed UTF-8 string pattern. The cursor holds the unconsumed view and its pattern. A checked match divides that view into the returned segment and the remaining text. Each result stays tied to the haystack after the cursor and pattern are dropped. The empty-pattern path steps between Unicode scalar boundaries. A reverse terminator skips only an initial empty segment caused by a trailing delimiter. [Checked iterator](../../std/utf8_split.vive) · [Remainder lifetime example](../../spec/examples/utf8-split-outlives-pattern.vive)

The Rust 1.88 receiver compared all emitted segments by ordinal, every byte in a selected segment and repeated exhaustion. On the source tree retained by `ff71d07f8`, the optimized and fatal-sanitizer builds matched Rust on 44,175 ordinary histories and 6,129 allocation refusals. The Reference interpreter replayed 327 complete frames. The inputs cover overlapping delimiters, owner-relative offsets, Unicode, invalid views, empty patterns, a shared owner and limits through `usize::MAX`. [Receiver](check_split_iter.py) · [Rust oracle](split_iter.rs)

All 75 three-language traversals returned the same complete segment stream. The marker includes opening the cursor and traversing it. The receiver checked all selected bytes outside the marker. These counts are guest instructions on the selected `bb4a5909` Core issuer with Clang 18.1.3.

| Forward split workload | Vive | C++ | Rust |
|---|---:|---:|---:|
| Empty pattern over 4,090 Unicode bytes | 245,669 | 162,174 | 164,199 |
| Dense one-byte pattern over 8,192 bytes | 1,097,903 | 1,098,184 | 893,178 |
| Overlapping three-byte pattern over 8,192 bytes | 1,686,321 | 293,668 | 338,296 |
| Late two-byte match over 65,536 bytes | 14,620 | 6,980 | 360,834 |
| Absent two-byte pattern over 65,536 bytes | 14,453 | 6,879 | 360,739 |

The initial version used 2,441,986 instructions on the dense one-byte workload. The unconsumed-view version reduced counts in 71 of 75 cases. Its four increases were reverse empty-pattern traversals. The full reverse Unicode split rose from 251,360 to 283,279 instructions. [Marked regions and controls](profile_search.py)

## Short literals in a borrowed cursor

Opening a split or match cursor packs patterns three to eight bytes long into a word. The cursor keeps the original pattern loan. One checked haystack read tests its first two possible alignments, or one alignment for an eight-byte pattern. Other positions use the ordinary literal search. A matched ASCII byte is a complete scalar, so its checked position supplies both boundaries without reading them again. Zero- and one-result splits keep the pattern loan and skip packing. [Search](../../std/utf8_search.vive) · [UTF-8 view operations](../../std/utf8_view.vive) · [Scalar boundaries and adjacent packed windows](ShortPattern.lean)

On `cb180d953` with the normal `bb4a5909` issuer, all 75 split and 18 match traces retained their complete Rust and C++ results. The expanded Rust corpora exercised both near-edge alignments, all short pattern widths, interior offsets and Unicode.

| Traversal over 8,192 bytes | Earlier Vive | Cached Vive | C++ | Rust |
|---|---:|---:|---:|---:|
| Split, one-byte periodic match | 1,097,903 | 876,757 | 1,098,184 | 893,178 |
| Split, overlapping three-byte pattern | 1,686,321 | 452,860 | 293,668 | 338,296 |
| Match indices, one-byte periodic match | 729,170 | 548,971 | 606,580 | 917,733 |
| Match indices, overlapping three-byte pattern | 1,589,963 | 370,839 | 170,708 | 344,419 |

These are guest instruction counts for the marked traversal. The longest rise across the 75 split cases was 15 instructions. The Rust receiver matched 52,620 ordinary and 7,513 allocation-denial split histories, with 391 full Reference frames. The match receiver matched 18,292 ordinary and 2,871 denial histories, with 139 Reference frames. [Split receiver](check_split_iter.py) · [Match receiver](check_matches.py)

The normal compiler built at public `6f7c5f4a` reproduced all 93 marked rows on `cad4421b4`. Every arm returned the same complete frame and instruction count as its earlier run. It also repeated all 60,133 split histories, 21,163 match histories, and the checked split-item lifetime case.

## ASCII words and trimming

The Rust 1.88 corpus compares each selected range and its bytes after forward, reverse and alternating reads. The cursor caches an aligned eight-byte whitespace mask separately at each end. The search clips its results to the original subrange, including positions inside an already cached word. The lane lemma in `WordWindow.lean` derives five-byte membership from the existing equality-mask proof.

On source `89848ed18` and normal issuer `a445d76ae`, the 64 KiB all-space forward case used 622,781 guest instructions, down from 1,441,829 in the scalar implementation. Rust used 1,638,445. The 8 KiB dense case used 522,407, versus 434,235 scalar and 225,350 Rust. Unicode forward traversal used 238,526, versus 282,779 scalar and 114,646 Rust. These counts cover the marked traversal or trimming operation. The program verifies the full output separately. [Vive fixture](ascii_region.vive) · [Rust control](ascii_regions.rs) · [Lane proof](WordWindow.lean)

## Borrowed UTF-8 lines

The Rust 1.88 oracle compares `lines` and the deprecated `lines_any` after cloning at four possible positions. It retains empty lines between terminators and preserves a lone CR at the end of the selected view. On source `1c213b1b` and ordinary compiler `50c0fc9e`, 35,134 ordinary and 3,197 forced-allocation histories passed, including 234 complete Reference frames. The checker, Reference and native export rejected using the cursor with another string. A line remained live after both cursors closed. [History](lines.vive) · [Rust control](lines.rs)

The search probes the nearest eight bytes, clips the mask to the substring, and scans the remaining interval only on a miss. The forward and reverse lane proofs in `WordWindow.lean` derive LF membership and bounds for the clipped word. Both print only `propext`, `Classical.choice` and `Quot.sound`.

At `91b8cbb4`, all 18 marked traversal frames matched Rust. For 8 KiB of short LF lines, forward traversal used 544,845 guest instructions versus 762,278 before the near-word probe and 501,646 in Rust. Reverse traversal used 681,059 versus 882,004 and 692,919. A 32 KiB line without LF took 8,544 versus 8,447 and 35,037. Construction, full output replay and destruction are outside these counts. [Marked comparison](profile_ascii.py)

With original-byte storage at `58d98b573` and ordinary compiler `600bb3a36`, the same 38,331 line histories passed. All 18 marked output frames and Rust counts matched the earlier run. Forward traversal of the 8 KiB LF and CRLF inputs used 385,260 and 256,785 guest instructions, versus Rust’s 501,646 and 362,689. The 32 KiB line without LF took 3,622 versus Rust’s 35,037. These counts cover traversal and the length result. Construction, byte-for-byte replay and destruction stay outside the marked region.

## Unicode whitespace and original ranges

The `Utf8Whitespace` cursor borrows words from the original string, supports independent clones and can read from either end. Unlike the ASCII method, Unicode whitespace includes vertical tab. Trim starts on the right so an all-whitespace input produces the empty range at its original start. The two one-sided operations preserve their own empty positions.

Rust 1.88, native release and fatal sanitizers agreed across 43,302 ordinary and 3,904 allocation-denied split and trim histories at `76c194eb4` with the normal `08a315448` compiler. Reference independently reproduced 288 complete frames. The native owner observer checked 13,990 ranges against Rust’s original byte offsets, including 1,110 accepted empty ranges. The scalar classifier matched all 1,112,064 Unicode scalars, including 25 whitespace values, and rejected all 2,048 surrogate values and the first out-of-range value. Forward and reverse decoding gave the same class for every valid scalar. A cloned cursor’s two retained words returned 42 after both cursors closed. Checking, Reference and native export each rejected a word read against a different string.

The trim fast path tests two consecutive edge bytes before classifying eight-byte words. Its exact six ASCII whitespace lanes are tab through carriage return and space. A non-ASCII byte stops this scan before scalar decoding resumes. The two Lean lane proofs in `WordWindow.lean` cover arbitrary words and all eight positions. They use `propext`, `Classical.choice` and `Quot.sound`.

All 42 marked result streams agreed with Rust. All 21 split rows retained the scalar implementation’s instruction counts. Trimming 64 KiB of whitespace at both ends used 549,135 instructions versus 1,245,300 for scalar Vive and 1,009,321 for Rust. With a central non-whitespace byte, those counts were 549,164, 1,245,337 and 983,127. On an 8 KiB dense input with short edges they were 194, 191 and 128. On mixed Unicode edges they were 380, 302 and 165. A one-byte guard lowered the 64 KiB whitespace result to 540,919 but raised the dense short-edge result to 276. The measurements count the selected operation; construction, output replay and destruction are outside the marked region.

## Dense single-byte splits

The forward iterator retains the remaining matches from one eight-byte window of the original string. Each resulting subview is still checked against the same owner. A short window or a missing delimiter uses the ordinary bounded search. The reverse direction keeps its existing search. The split range length is read when the remaining length or the trailing empty item is needed.

At source `2686332dc` the 60,133 Rust/native split histories agreed, including 7,513 allocation denials and 391 complete Reference frames. All 75 marked Rust outputs matched the original source. The 8 KiB dense case used 830,674 guest instructions versus 852,165 with deferred lengths alone and 884,953 before either change. Rust used 893,178. On overlapping delimiters the three Vive counts were 348,530, 346,491 and 354,701, versus Rust’s 338,296.

A Xeon Platinum 8573C ran two link layouts with eight accepted pairs per comparison. The buffered implementation took 99.25 and 99.20 µs against 108.21 and 106.75 µs with deferred lengths alone. In separate direct pairs, the deferred-length version took 108.16 and 106.77 µs against the published implementation’s 112.40 and 112.35 µs. Rust took 49.54 and 49.60 µs against 108.04 and 106.73 µs for deferred lengths. On overlap the two Vive variants were within 0.3%. The region includes split traversal and its scalar result. Construction, independent byte replay and destruction are outside the region.

## Indexed edits and storage

Insertion takes a scalar or a borrowed string at a byte boundary. Removal returns
the original scalar. Range replacement checks both boundaries before it edits
the destination. A live view prevents an edit to its source.

The Rust corpus and observed native runner compare complete returned byte frames
and confirm that refusal or a mutation without allocation keeps the original
backing. The indexed replay checks every Unicode scalar and the three entry
controls. Add `--full-reference` to replay every saved insert, remove and
range-deletion case in Reference.

```sh
python3 core/bench/utf8-mutate/check.py "$PWD/core" /tmp/vive-text-histories
python3 core/bench/utf8-mutate/check_indexed_roundtrip.py "$PWD/core" /tmp/vive-text-histories /tmp/vive-text-indexed
python3 core/bench/utf8-mutate/check_capacity.py "$PWD/core" /tmp/vive-text-capacity
python3 core/bench/utf8-mutate/check_replace.py "$PWD/core" /tmp/vive-text-replace
python3 core/bench/utf8-mutate/check_replace_loan.py "$PWD/core" /tmp/vive-text-loans
```

Use fresh output directories, a built Core issuer, Clang, Rust 1.88 and Lake.
