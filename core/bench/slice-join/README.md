# Concatenating and joining nested slices

`slice_concat<T>` opens a clone cursor on `Vector<T>[]`. `slice_join<T>` also borrows a `T[]` separator. Both precompute the required length and reserve their output before requesting a clone. The pending slot retains the partially initialized vector. A successful put advances by one element. In the paired cursor, `with edit` advances the row position or the separator position. Retry exposes the same item again. Finish requires a complete vector. Into-partial returns the prefix already cloned. For copyable elements, [`slice_join_copy(rows, sep)?`](../../std/owned-vector.md#copy-a-typed-slice) builds the complete vector. Empty rows count as rows, so separators still appear between consecutive empty rows. [Library](../../std/slice_join.vive)

The generic join keeps both original slice descriptors live. Each borrowed item can originate from either descriptor. The checker rejects changing their order, swapping the member positions, or releasing either root while the position is live. The example moves a `Position@a` into the first field of `Cursor@a&b` and constructs the second position at `b`. It reads two different positions of one backing and returns 511 through Reference and native execution. The [generic root constructor](paired.vive) creates both positions in one expression. `JoinRoots<word>@rows&sep` supplies the view for each fresh field. The [historical checker](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/bench/slice-join/scope_check.py) also compared an earlier compiler that rejected the pair declaration. [Scope receiver](scopes.vive) · [Checker and native-export refusals](scope_check.py)

The [word client](words.vive) shares its [row builder](row.vive) with the [timed callers](cost.vive). The word corpus compares all output words and unused output bytes with Rust 1.88 slice `concat` and `join`. It covers 7,260 histories, including 4,384 invalid subranges, 1,811 valid empty outputs and 56 injected allocation refusals. Native release and fatal-sanitizer builds agree; 63 histories also run through Reference. [Word receiver](words.vive) · [Rust comparator](stock.rs)

The [mandatory-element client](held.vive) instantiates the same cloning loop for concat and join. Its oracle calls Rust's real clone implementations, checks original payload addresses, and catches a selected clone panic. In Vive the caller can recover the completed prefix, inspect it and settle each original and clone exactly once. Rust's completed clone log supplies the observable prefix when the standard operation unwinds. Across 9,696 histories this includes 697 caught clone panics, 58,728 original releases, 2,258 clone releases and 196 allocation denials. Twenty-two denied clones returned a partial vector. O3 and fatal sanitizers agree. Fifty Reference histories, including selected allocation denials, check the exact output bytes and complete settlement. [Rust ownership probe](held.rs) · [Native, allocator and Reference replay](held_check.py)

The Rust method inventory marks concat, join and its deprecated connect alias limited. These procedures accept nested vectors and borrowed typed separators. Other Rust `Borrow` receivers and string joins need separate providers.

## Run the word and partial-clone checks

From `core/`, run `lake build vive nativeC referenceCases` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
python3 bench/slice-join/scope_check.py "$PWD" "$out/scopes"
python3 bench/slice-join/check.py "$PWD" "$out/words"
python3 bench/slice-join/held_check.py "$PWD" "$out/owners"
```

To measure the two join workers, also build `loopPlans` and run
`python3 bench/slice-join/profile.py "$PWD" "$out/cost"`. The script
selects each worker by its source name using `vive loops`. It needs
Clang 18, Clang++ 18 and Valgrind.

## Original join instructions

Clang 18.1.3 compiled the word provider, the generic clone cursor instantiated at word, and the matched C++ provider with O3 and x86-64-v3. Rust used 1.88.0 at the same target. Each caller constructs the same nested rows, enters its actual join worker, then independently drains and checks the complete result. The inclusive Callgrind region starts at the named worker and includes result allocation. Input construction and output verification are outside that worker. [Instruction counts](results/instructions.tsv) · [Worker binding and replay](profile.py)

| Rows × width, separator length | Word provider | Generic word clone | Rust | Clang++ |
| --- | ---: | ---: | ---: | ---: |
| 1 × 65,536, gap 4 | 852,350 | 1,638,773 | 524,681 | 524,749 |
| 256 × 256, gap 4 | 869,473 | 1,664,821 | 68,789 | 95,125 |
| 4,096 × 16, gap 1 | 991,618 | 1,810,801 | 283,812 | 655,808 |
| 4,096 empty rows, gap 1 | 127,191 | 172,226 | 246,777 | 401,685 |

The original word provider copied each resident through a separate borrow and put. The comparisons count instructions in the original `590a8fd1` workers. They do not measure elapsed time.

## Bulk word join

From `core/`, run `CC=gcc python3 bench/slice-join/bulk/check.py "$PWD" "$(mktemp -d)/append"` to check the scalar copy used by bulk append. It compares [word](bulk/word.vive), [f32](bulk/f32.vive) and [f64](bulk/f64.vive) bits and checks that the copy created no owner.

The [image client](bulk/image.vive) reads each scalar from an eight-byte little-endian cell. Binary32 uses the low 32 bits and requires zero upper bits. The output reserves `cap` cells for the destination, then writes the untouched source. The result holds the destination length above two status bits. Values 0, 1 and 2 mean refusal, success and invalid source view. [Slice copy](../slice-range-transforms/README.md#copying-from-a-disjoint-slice) uses the same format.

The direct provider copies whole rows and separators from shared slices into one reserved destination. When the output consists only of separators, it delegates to `vector_from_slice`. The generic clone cursor still visits every original element and handles a fallible clone individually.

On a Xeon Platinum 8573C, `64e489ec` with the `6ad9f112` native issuer used 73,298 instructions for 256 × 256 words with a four-word separator. The original word provider used 869,473, Rust 68,789 and matched Clang++ 95,125. For 4,096 empty rows and a one-word separator, the word provider used 22,625 instructions, down from 127,191. [All seven shapes and four workers](results/bulk-instructions.tsv)

The complete join with result allocation took 16.19/16.30 µs across two link layouts for the 256 × 256 case, versus 65.62/65.69 µs in its paired original provider. In separately paired cells, the new provider took 16.13/16.26 µs versus Rust's 15.78/15.77, and 16.22/16.21 µs versus Clang++'s 16.91/16.87. The repeated one-word separator case took 2.25/2.28 µs versus the original 9.48/7.27. The one-row case remained close to stock Rust and Clang++.

The complete run admitted 336 pairs across 42 cells. Each arm's pilot ran for at least 30 ms of child CPU time before calibration. Minimum admitted CPU/wall was 0.9934 and the parked sibling took zero ticks. A preliminary 64-call pilot was dominated by startup on the no-row case. Its incomplete cohort is separate. Input construction, output verification and destruction are outside the operation clock. [Paired medians and quartiles](results/bulk-elapsed.tsv) · [Executable bindings](clock_products.py)

A separate dedicated Xeon Platinum 8573C run measured the rebuilt provider at `290f9dad`, issued by `ef33255f`. For 256 rows of 256 words with four separator words, the worker took 13.46–13.67 µs versus 54.56–55.30 µs for the previous provider. Its paired median was 1.016–1.034 times Rust 1.88. For 4,096 rows of 16 words, the worker took 30.21–30.99 µs versus 27.09–27.37 µs for Rust. The interval includes result allocation and the complete join. Row setup, digest and destruction are outside it.

The table keeps this source and issuer separate from the earlier `64e489ec` / `6ad9f112` run. All 42 cells filled, using 336 admitted pairs and 936 fresh subjects. The minimum accepted CPU-to-wall ratio was 0.9974 and the parked sibling accrued zero ticks. Independent replay of the raw observations reproduced all 126 paired quantiles and 84 arm medians within one displayed nanosecond. [Rebuilt provider elapsed times](results/bulk-current-elapsed.tsv)
