# Concatenating and joining nested slices

`slice_concat<T>` opens a clone cursor on `slice<Vector<T>>`. `slice_join<T>` also borrows a `slice<T>` separator. Both precompute the required length and reserve their output before requesting a clone. The pending slot retains the partially initialized vector. A successful put advances by one element. Retry exposes the same item again. Finish requires a complete vector; into-partial returns the prefix already cloned. `slice_join_words` performs the word copies internally. Empty rows count as rows, so separators still appear between consecutive empty rows. [Library](../../std/slice_join.vive)

The generic join keeps both original slice descriptors live. Each borrowed item can originate from either descriptor. The checker rejects changing their order, swapping the member positions, or releasing either root while the position is live. The example reads two different positions of one backing and returns 511 through Reference and native execution. An earlier compiler rejected its pair declaration. [Scope receiver](scopes.vive) · [Checker and native-export refusals](scope_check.py)

The word corpus compares all output words and unused output bytes with Rust 1.88 slice `concat` and `join`. It covers 7,260 histories, including 4,384 invalid subranges, 1,811 valid empty outputs and 56 injected allocation refusals. Native release and fatal-sanitizer builds agree; 63 histories also run through Reference. [Word receiver](words.vive) · [Rust comparator](stock.rs)

The mandatory-element corpus calls Rust's real clone implementations, checks original payload addresses, and catches a selected clone panic. In Vive the caller can recover the completed prefix, inspect it and settle each original and clone exactly once. Rust's completed clone log supplies the observable prefix when the standard operation unwinds. Across 9,696 histories this includes 697 caught clone panics, 58,728 original releases, 2,258 clone releases and 196 allocation denials. Twenty-two denied clones returned a partial vector. O3 and fatal sanitizers agree. Fifty Reference histories, including selected allocation denials, check the exact output bytes and complete settlement. [Rust ownership probe](held.rs) · [Native, allocator and Reference replay](held_check.py)

The Rust method inventory marks concat, join and its deprecated connect alias limited. These procedures accept nested vectors and borrowed typed separators. Other Rust `Borrow` receivers and string joins need separate providers.

## Native instructions

Clang 18.1.3 compiled the word provider, the generic clone cursor instantiated at word, and the matched C++ provider with O3 and x86-64-v3. Rust used 1.88.0 at the same target. Each caller constructs the same nested rows, enters its actual join worker, then independently drains and checks the complete result. The inclusive Callgrind region starts at the named worker and includes result allocation. Input construction and output verification are outside that worker. [Instruction counts](results/instructions.tsv) · [Worker binding and replay](profile.py)

| Rows × width, separator length | Word provider | Generic word clone | Rust | Clang++ |
| --- | ---: | ---: | ---: | ---: |
| 1 × 65,536, gap 4 | 852,350 | 1,638,773 | 524,681 | 524,749 |
| 256 × 256, gap 4 | 869,473 | 1,664,821 | 68,789 | 95,125 |
| 4,096 × 16, gap 1 | 991,618 | 1,810,801 | 283,812 | 655,808 |
| 4,096 empty rows, gap 1 | 127,191 | 172,226 | 246,777 | 401,685 |

The word provider currently copies each resident through a separate borrow and put. The comparisons count instructions in the original `590a8fd1` workers. They do not measure elapsed time.
