# Shared predicate splitting

The four constructors follow Rust 1.88 slice `split`, `rsplit`, `splitn`, and `rsplitn`. Open the cursor with a shared slice, as in `slice_split(data)?` or `slice_rsplitn(data, limit)?`. The steps, probe and finish all read `data`. The caller keeps predicate state in its own frame. Each probe provides a shared reference to the original element. The caller evaluates its predicate and gives the answer back to the scan. Finishing the scan returns a subslice of the original data and a cursor for the remaining interval. This interface does not accept a first-class Rust-style closure.

Only unbounded cursors support advancing from either end. A bound of zero yields no chunks. A bound of one yields the entire remainder without probing an element. Adjacent separators and separators at either end yield empty chunks in Rust traversal order.

The [predicate client](trace.vive) instantiates one walk for each direction policy. It shares a [predicate and digest](predicate.vive) with the [inclusive client](../slice-split-inclusive/trace.vive).

In the [held client](held.vive), each step moves the previous position or probe. Its `using on fail` block closes that position if the step refuses. The first element reference and two result slices remain tied to `data`, so the client can inspect them after dropping the final position.

For a fixed equality separator, keep a shared reference to the key and call `slice_split_next_equal(data, edit iter, needle)?`. Each call advances the existing cursor and returns an original subslice. Unbounded cursors also support `slice_split_next_back_equal`. The separator may live outside the source. A bounded final part returns the whole remainder without comparing its elements.

The [equality receiver](equality/check.py) compares the exact order of key comparisons and the source offsets of returned subslices against Rust. It covers independent owner keys, duplicate runs, empty slices, mixed directions, early stop and allocation refusal. Run it from `core` with `lake env python3 bench/slice-split/equality/check.py /tmp/vive-split-equality "$PWD"`.

From `core`, run the following with the named tools built and Rust 1.88 selected.

```sh
lake env python3 bench/slice-split/check.py --sanitize
lake env python3 bench/slice-split/held_check.py
lake env python3 bench/slice-split/negative.py
lake env lean bench/slice-split/Split.lean
```

The Rust receiver calls the standard methods with its stateful predicates. The split probe replays every input and allocation refusal in Reference. The native receiver checks values and call order. A second build records predicate addresses, returned chunk contents, allocations, and destruction of the original residents. The held-borrow client keeps a reference to a mandatory resource and an earlier chunk live through later traversal, including when a later allocation fails. Four rejected clients cover the bounded cursor direction, a probe from another root, private cursor construction, and releasing a borrowed source. The crossed-root refusal names the selected `answer` procedure and its type arguments in the caller’s scope. The Lean proofs cover cursor progress, separated intervals, and the elements of a returned subrange.

### Resident queries

Run `python3 bench/slice-split/query/measure.py --out /tmp/vive-split-queries` from `core/` to compare the [predicate workload](query/workload.vive) with Rust. Include `--cpu N` to time traversal on CPU N. Each predicate reads the first resident and counts every probe. In periodic modes every eighth probe also matches. The alternating mode tries one step from each end in turn, stopping when either step refuses. The [fixed-key control](query/equal.vive) accepts mode 2 and uses the same [resident inputs](../slice-chunks/traversal/inputs.vive).

### Borrowed-key traversal cost

The forward equality step checks the remaining end against the original source once and scans a shared prefix with the cursor's original index. For a single separator at the front, both Vive and Clang++ execute five additional instructions per additional word. At 65,536 words the original Vive scan executed 524,346 instructions, the prefix scan 327,742 and Clang++ 327,749. With a separator every four words the respective counts were 786,474, 606,253 and 589,877.

The [elapsed results](equality/elapsed.tsv) compare the prefix scan with the original checked scan and with Clang++ 18.1.3 using libstdc++ 14 `std::views::split`. Each cell contains eight admitted pairs on one physical core, with 175 ms of traversal targeted per arm and both link orders measured separately. For 65,536 words with one separator, the prefix took 22.3 µs versus Clang++ 22.3 µs in clock-first order. In kernel-first order the paired medians were 1.17 times Clang++ and 0.72 times original Vive. At 4,096 words in kernel-first order the prefix was 1.20 times original Vive, the only regression among the 16 comparisons with the original. For 65,536 owning elements the prefix took 0.90–0.91 times original Vive with one separator and 0.86 times with frequent separators. These timings cover complete forward traversal and exclude input construction. The separate Rust 1.88 receiver checks behavior and ownership.
