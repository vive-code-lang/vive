# Linked list extraction

The caller walks the original nodes from front to back. Every predicate visit owns one element until the caller restores it or extracts it. Closing the walk leaves unvisited nodes in place. The Rust 1.88 oracle calls `LinkedList::extract_if` on boxed tickets, records the input address of every original payload and catches a panic after a predicate mutation. The native caller writes the visited, extracted and surviving values in order. Its allocator checks original pointer identity and payload bits at each release. [Rust caller](stock.rs) · [Vive caller](held.vive) · [Native and Reference replay](check.py)

The [extractor](held.vive) and [mutable iterator](mutable.vive) share
[setup and ticket disposal](tickets.vive). A denied replacement restores
the original resident before closing. Both probes record the survivors
in list order.

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run both the extraction and mutable iteration probes.

```sh
out=$(mktemp -d)
python3 bench/linked-extract/check.py "$PWD" "$out/extract"
python3 bench/linked-extract/check_mut.py "$PWD" "$out/mutate"
```

The owning replay on `e94d0171`, issued by `1edbd3ab`, matched 1,500 Rust histories, 440 predicate panics, 1,323 extracted items and 11,160 original releases. It includes alternating end insertion, arena reuse, zero and short yield limits, all three list layouts, 362 chosen allocation failures and 90 Reference images. Normal native and fatal Clang address, undefined-behavior and leak sanitizer runs agreed. The compiler rejects discarding an unsettled ticket and unlinking a visit with a live loan.

## Native work

The [extraction](walk.vive) and [cursor](cursor.vive) workers share the
[word predicate and list setup](cost.vive). The [driver](perf.py) binds
the cursor and all its imports to the earlier SDK. The issuing compiler
must accept that SDK's source. Set `RUSTC` to the Rust 1.88 compiler
and `PREVIOUS_CORE` to the earlier checkout's `core/` directory. Run
the driver from `core/` with Clang 18 and Valgrind installed.

```sh
python3 bench/linked-extract/perf.py "$PWD" "$PREVIOUS_CORE" "$(mktemp -d)/native"
```

The measured interval begins with a populated list. It includes predicate mutation, unlinking selected nodes, and folding their values. The survivor drain runs outside the interval, and its full digest still has to match for every executable. The archived comparison used the cursor and link operations on `1edbd3ab` and that revision's compiler for both Vive workers. Rust 1.88 used `LinkedList::extract_if` and Clang++ 18 used `std::list`. Two link layouts passed 56 whole-result controls.

With 65,536 nodes, extracting half took 3,145,766 instructions against 3,506,221 using the previous Vive cursor and 5,308,296 in Rust. Extracting every node took 4,522,022 against 5,111,853 and 9,830,280. Keeping every node remained costly at 1,441,838 against Rust's 786,461. Stopping after eight extractions took 805 against the previous cursor's 901 and Rust's 1,172. These are inclusive worker instruction counts from the source at `1883e4d5`. [All 28 counts](results/instructions.tsv) · [Workload and native bindings](perf.py)

On a dedicated Xeon Platinum 8573C, extracting half of 65,536 entries took 164–171 µs in Vive and 685–687 µs in Rust 1.88. Keeping every entry took 121–122 µs versus 125–126 µs. Extracting all entries took 228–240 µs versus 432 µs. Stopping after eight visits took 83–86 ns versus 140–149 ns. The two values in each range come from two executable layouts. Timing included predicate mutation, transfers and folding extracted values. Constructing the input and draining survivors were outside the measured interval.

The source was `1883e4d5`, issued with `1edbd3ab`. There were eight admitted pairs per cell across 42 cells and 930 fresh subjects. The minimum accepted CPU-to-wall ratio was 0.9978, with zero parked-sibling ticks. The full table includes the existing Vive cursor and Clang++ controls. [Paired elapsed times](results/elapsed.tsv)

## Double-ended mutable iteration

A mutable walk consumes the list and tracks both endpoints and an exact remaining length. A visit owns one element. The caller can edit it or supply a replacement, then restore it to the vacated slot before advancing from either end. Closing early returns the whole list. Rust permits several distinct mutable references to remain live at once. [Checked operations](../../std/linked_list.vive) · [Vive caller](mutable.vive) · [Rust caller](mut_stock.rs)

Source `76dd2220` and compiler `36fcf7a4` agree with Rust 1.88 in 840 histories, observing 12,024 final residents and 3,060 distinct, byte-identical replacements. All 198 denied replacements return exactly the original identities and image of stopping before that visit. Another 90 setup denials release the live prefix. The reference interpreter matched 74 complete frames. The checker and native exporter both reject losing an unsettled visit, advancing the suspended iterator twice and moving a shared list. The original extraction suite also passes with the shared replay helpers. [Qualification](check_mut.py)

From `core/`, run `python3 bench/linked-extract/check_mut.py /path/to/built/core /tmp/vive-list-mut` with Clang in `CC` and Rust 1.88 in `RUSTC`.
