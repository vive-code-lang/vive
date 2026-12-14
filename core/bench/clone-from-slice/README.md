# Clone into an existing vector interval

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run `python3 bench/clone-from-slice/check.py "$PWD" /tmp/vive-clone-slice`. Add `--borrowed` for the borrowed-input fixture. The output directory holds generated products.

The [cursor client](owners.vive) and [mutable child client](borrowed.vive)
share the [table and output code](inputs.vive). `clone_case` reports
completion (11), a mismatched interval (13) or interruption (17), then
writes the visit count and both tables. For the clock, `word_case` and
`held_case` start after constructing both tables and stop before writing
the output. Only the timed exports call the foreign clock.

`slice_clone_from<T>` takes a borrowed source slice and an owned destination vector. It validates the destination interval and checks equal lengths before replacing an element. Each visit lends the source item and transfers the original destination item. A provider can update and return that item, including its existing allocation, or settle it and return a replacement. A completed step writes back to the same position. Finishing early leaves every unvisited destination unchanged. The source remains borrowed throughout.

The checker ties each visit to the exact source descriptor, rejects writing through the vector while its own source view is live, and requires the client to settle a visit that holds a mandatory item. The library makes no allocation. A particular clone provider may allocate and fail. This covers a caller-supplied clone operation on a vector interval. Rust also accepts arbitrary mutable subslices and invokes its Clone trait directly. [Implementation](../../std/slice_clone.vive) · [Native ownership client](owners.vive)

At `cfb4102a` through compiler `a8b76574`, the Rust 1.88, reference and native receivers agreed on complete element contents, allocation identity and release histories. The optimized and fatal ASan/UBSan receivers matched Rust on 736 ordinary and 240 allocation-denied histories. Across both sets, 76 completed, 622 refused the range or length, 64 stopped during cloning, and 214 refused during construction. The receivers observed 14,837 original releases. The reference machine agreed on 65 complete histories. Three negative programs failed in both checking and native export. [Rust receiver](stock.rs) · [Replay](check.py)

The clock used `eda45ac8` through `f35ec1b5`, stock Rust 1.88 and Clang++ on a Xeon Platinum 8573C. Each of 48 cells admitted all eight balanced pairs, across 1,164 processes and 396 pilots. The minimum admitted child CPU/wall ratio was 0.9982 with zero parked sibling ticks. Source construction, destination initialization and final destruction are outside each timed call. The measured replacements include the provider's allocation and disposal. [All cells and paired quartiles](results/elapsed.tsv)

| Full destination, first layout | Vive | Rust | Clang++ |
| --- | ---: | ---: | ---: |
| 65,536 words | 14.23 µs | 11.05 µs | 11.13 µs |
| Reuse 4,096 boxes | 7.83 µs | 3.51 µs | 3.49 µs |
| Replace 4,096 boxes | 32.65 µs | 35.87 µs | 39.39 µs |

## Current integration

Source `bd804892` preserves the clone-into-range implementation against the published cached sorter. With the stock compiler on `3b8caf05` and the integrated compiler `8cb65a78`, Rust 1.88, the optimized native build, and the fatal sanitizer build agreed on all 736 ordinary cases and 240 injected allocation failures. Both issuers produced the same complete case tapes, including 14,837 releases and 65 Reference histories. The bounds and equal-length checks run before exchanging the first resident. A refusal during cloning retains the completed prefix. [Ownership receiver](check.py)

The following counts cover one clone into an existing destination, with construction and full-content checks outside the measured region. They use the actual `8cb65a78` compiler on source `fa1e4696`. Rust and Clang++ used fewer instructions to reuse existing boxes, while Vive used fewer guest instructions to copy an entire word range. The elapsed measurements above were made on the earlier source. [Reproduce with `--instructions`](perf.py)

| Full destination | Vive instructions | Rust instructions | Clang++ instructions |
| --- | ---: | ---: | ---: |
| 65,536 words | 57,544 | 524,288 | 525,139 |
| Reuse 4,096 boxes | 110,632 | 18,463 | 20,504 |
| Replace 4,096 boxes | 717,827 | 676,004 | 693,944 |

## Clone directly into a mutable child

`slice_clone_from_by<P,T>` checks equal lengths before calling the provider. It lends each source item and gives the provider the original destination slot. The provider can reuse an allocation or replace it. On refusal, the slot still contains the item returned by the provider. A source in separate storage works with both whole and interior destinations. [Implementation](../../std/slice_clone_by.vive)

In the [overlapping receiver](borrowed-overlap.vive), `slice.view src right ?` borrows the right child. Cloning into `right` while reading `src` is rejected. The diagnostic names `right` and shows where `src` was bound. Change the destination to `left` to copy into the disjoint sibling. The older compiler `8cb65a78` also rejected that disjoint copy.

Source `24cfc718` produced the same nine complete case, result and Reference tapes through both interfaces, including 14,837 original releases. Using the mutable child reduced instructions on each of the nine nonempty cases. The empty word case tied. The two empty boxed cases rose from 27 to 31 instructions. Each benchmark preflights the full destination digest with Rust and Clang++. [Replay with `--borrowed`](check.py) · [Instruction measurements with `--borrowed --instructions`](perf.py)

| Full destination | Vector cursor | Mutable child | Rust |
| --- | ---: | ---: | ---: |
| 65,536 words | 57,544 | 45,213 | 524,288 |
| Reuse 4,096 boxes | 110,632 | 77,865 | 18,463 |
| Replace 4,096 boxes | 717,827 | 652,294 | 676,004 |

The matched clock ran the cursor, mutable child and Rust programs built from `24cfc718` through `8cb65a78` on a Xeon Platinum 8573C. It admitted eight balanced pairs for each of 16 cells, across two link layouts. Of 153 attempts, 128 passed. The minimum admitted child CPU/wall ratio was 0.9952 and every admitted child saw zero busy ticks on the parked sibling. Times cover the clone call, including allocation when the provider replaces an item. [All paired medians and quartiles](results/borrowed-elapsed.tsv)

| Case | Mutable child / cursor, paired median | Mutable child / Rust, paired median |
| --- | ---: | ---: |
| 65,536 words | 0.977–1.024 | 1.289–1.294 |
| Reuse 4,096 boxes | 0.557–0.559 | 1.222–1.236 |
| Replace 4,096 boxes | 0.934–0.946 | 0.857–0.881 |
| Reuse 2,048 interior boxes | 0.598–0.600 | 1.221–1.241 |

The mutable-child provider reduced whole-box reuse to about 5.2 µs, from about 9.4 µs with the cursor. The Rust comparison took about 4.2 µs. Raw instruction counts also fell for whole-word copying, but its elapsed result changed direction across layouts.
