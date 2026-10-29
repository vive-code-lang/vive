# Linked list extraction

The caller walks the original nodes from front to back. Every predicate visit owns one element until the caller restores it or extracts it. Closing the walk leaves unvisited nodes in place. The Rust 1.88 oracle calls `LinkedList::extract_if` on boxed tickets, records the input address of every original payload and catches a panic after a predicate mutation. The native caller writes the visited, extracted and surviving values in order. Its allocator checks original pointer identity and payload bits at each release. [Rust caller](stock.rs) · [Vive caller](held.vive) · [Native and Reference replay](check.py)

The owning replay on `e94d0171`, issued by `1edbd3ab`, matched 1,500 Rust histories, 440 predicate panics, 1,323 extracted items and 11,160 original releases. It includes alternating end insertion, arena reuse, zero and short yield limits, all three list layouts, 362 chosen allocation failures and 90 Reference images. Normal native and fatal Clang address, undefined-behavior and leak sanitizer runs agreed. The compiler rejects discarding an unsettled ticket and unlinking a visit with a live loan.

## Native work

The measured interval begins with a populated list. It includes predicate mutation, unlinking selected nodes, and folding their values. The survivor drain runs outside the interval, and its full digest still has to match for every executable. The Vive comparator uses the preexisting cursor and link operations on `1edbd3ab`. Both Vive workers share this compiler. Rust 1.88 uses `LinkedList::extract_if` and Clang++ 18 uses `std::list`. Two link layouts passed 56 whole-result controls.

With 65,536 nodes, extracting half took 3,145,766 instructions against 3,506,221 using the previous Vive cursor and 5,308,296 in Rust. Extracting every node took 4,522,022 against 5,111,853 and 9,830,280. Keeping every node remained costly at 1,441,838 against Rust's 786,461. Stopping after eight extractions took 805 against the previous cursor's 901 and Rust's 1,172. These are inclusive worker instruction counts from the source at `1883e4d5`. [All 28 counts](results/instructions.tsv) · [Workload and native bindings](perf.py)
