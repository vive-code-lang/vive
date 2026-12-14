# Adjacent vector deduplication

Import the named workers from `std.vector_dedup_by`. `scan := vector_dedup_by(move vec)?` takes ownership of the vector and holds its first element. An empty vector comes back on the refusal exit. Each successful `vector_dedup_pair` yields a mandatory decision, the later element, and the last kept element, in the order Rust supplies to `Vec::dedup_by`. The caller can mutate or replace either value. For `dedup_by_key`, project the later element first, then project the earlier one and compare the two keys.

An equal decision transfers the updated earlier element back to the scan. The caller still owns the later duplicate and chooses when to settle it. A distinct decision refills the original backing with the updated earlier element and carries the later one forward. Finish restores the last kept element and compacts the untouched suffix in its original order. A client interrupted during comparison can take the distinct exit and immediately finish. The scan and pair are origin-private mandatory resources. The checked language requires every path to settle or transfer them.

In the [typed trace](trace.vive), `cursor_dedup` takes the distinct
exit after an interrupted comparison. The [held duplicate](held.vive)
stays live while the caller finishes and releases the vector. The
[shared comparison](shared-owners.vive) logs both identities in call
order. The [projection policy](projected-owners.vive) owns and settles
each temporary key independently of the corresponding resident.

The Rust 1.88 replay invokes both standard methods, mutates payloads, interrupts on either argument, and catches real predicate unwind. The Vive client explicitly settles its decision on interruption. Across 2,016 Rust cases and 2,332 native allocation histories, the replay matched 14,968 visits to original owners, 864 interruptions, survivor order, capacity, backing address, drop order and retained mutations. Both pristine and observed Clang programs agreed. Another 144 cases keep a non-disposable duplicate across a second pair and vector finish. All 144 matched the Reference interpreter, as did 57 sampled general histories. Five malformed clients fail checking. Three compaction theorems cover taking the later element, finishing an equal pair, and restoring both elements on a distinct or interrupted decision. [Rust implementation](https://github.com/rust-lang/rust/blob/1.88.0/library/alloc/src/vec/mod.rs#L2205-L2251) · [Owner replay](check.py) · [Mandatory duplicate](held_check.py) · [Refill proofs](Adjacent.lean)

### Direct callbacks

`vector_dedup_by_with` calls `same_vector_dedup_items` with the later resident first and the last kept resident second. Updates to either resident are visible on both ordinary exits. `vector_dedup_by_key` projects those two residents in the same order and compares their keys. Empty and singleton vectors invoke no callback.

For mandatory resources, `vector_dedup_by_with_settlement` lets a policy consume each duplicate. `vector_dedup_by_key_with_policy` also lets it compare borrowed keys and settle temporary keys. Both forms use one compaction loop. A comparison refusal restores the edited residents ahead of the unread suffix. When a duplicate’s settlement refuses, that duplicate has already been consumed.

For a read-only predicate, call `vector_dedup_by_ref` and bind
`same_vector_neighbors` and `settle_vector_dedup_value` on the same policy.
The [method declaration](../../std/vector_dedup_by.vive) groups the loans
as `later earlier:&T`. The prefix scan keeps one loan for the next comparison.
Once it finds a duplicate, it ends both loans, leaves the distinct prefix in
place and settles the duplicate without comparing it again. From then on it
borrows each pair and consumes each discarded owner. A refused comparison preserves
both residents. A refused settlement has already consumed its duplicate.

`check_shared_owners.py CORE OUTPUT` compares each surviving owner, callback
event and disposal against Rust. It also checks allocation refusal and rejects
a caller that retains a loan into the vector across compaction. Use Rust 1.88.0
and a fresh output directory.

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation). Run the owner replay with the output directory first and compiler directory second.

```sh
lake env python3 bench/vector-dedup-by/check.py "$(mktemp -d)/dedup" "$PWD"
```

The runner compares the direct operations and the public cursor on the same Rust cases, recording every mutable visit and allocation release. `check_settlement.py --out OUTPUT` runs the mandatory resident and projected-key histories, then checks invalid policy and disposal combinations through Core admission, Reference and C export. Use a new output directory and point `RUSTC` at Rust 1.88.0 for both suites. The five-column `stock.inputs` file drives the Rust binary. The six-column `cases.tsv` and `cursor.inputs` files drive the native binary. Pipe a single saved row into `OUTPUT/observed/native` to replay it.

Call `vector_as_slice(&vec)?` from `std.slice` to borrow the whole initialized vector. An empty result has the same borrow lifetime and a null native address, even if the vector holds reserved storage. The [replay](trace.vive) opens a child slice so the [observer](host.c) can check the returned descriptor against the original allocation. `vector_is_empty` reads the vector length through a shared reference.

On Apple M5 Max, the direct operations and the explicit cursor produced identical results on all 2,412 native allocation schedules. Both matched 2,096 Rust cases, including 920 interruptions and 15,384 visits to the original mutable residents. Reference replayed 59 selected schedules per route. The 2,016 Rust rows and 2,332 native rows retained from the keyed-vector checkpoint also matched.

| Mandatory policy | Rust cases | Native schedules | Reference probes | Observed releases |
| --- | ---: | ---: | ---: | --- |
| Projected keys and residents | 522 | 732 | 67 | 5,004 keys and 4,983 residents |
| Mutable adjacent residents | 279 | 369 | 34 | 2,193 residents |

The adjacent cases include 120 comparator and 21 disposer refusals. Six invalid clients were rejected through each of Core checking, Reference execution and C export. Separate native package clients matched the Reference answers for 48 projected-key and 26 adjacent inputs, first with the library source present and again after replacing it with a prebuilt package and removing that source. The raw tables, inputs and qualifications are available through `python3 scripts/artifacts.py restore core-vector-dedup-policies --from release`. [Producing revision](https://github.com/vive-code-lang/vive/commit/b1fc2ff6541288b762421ebf52bf901a11e43843) · [Private evidence archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-vector-dedup-policies-20261107.tar.gz)

### Policy execution in Core

The [installed method reader](../../../proofs/lean/ViveProofs/Libraries/Authored/Deduplication.lean)
links the mutable, projected and read-only callbacks to their selected methods.
[Public.executes](../../Vive/Core/Reference/Library/VectorDedup/Adjacent/Policy.lean)
proves the capacity, survivor order, edited values, callback states, memory
and exit specified by the [adjacent fold](../../Vive/Core/Reference/Library/VectorDedup/Adjacent/Model.lean).
For input length `n < 2^64`, the Reference machine needs at most
`9*n + 6` instructions plus the budgets of the decisions and settlements
it reaches. The default wrapper uses four more instructions and its
settlement releases the discarded value in two.

The [projected decision](../../Vive/Core/Reference/Library/VectorDedup/Adjacent/Keys.lean)
projects later then earlier. Once both keys exist, it borrows them for
equality and settles them in reverse order, even if equality or the first
settlement refuses. A refused projection keeps its edits and settles any
key already produced. `DefaultKey.compared` derives equality for keys
in the selected structural plan’s domain. `DefaultKey.settled` proves
ordinary release for both temporary keys.

For a read-only predicate, [Shared.Certificate.executes](../../Vive/Core/Reference/Library/VectorDedup/Shared/Execution.lean)
proves the same capacity, order, policy state, memory and exit as the
[borrowed comparison fold](../../Vive/Core/Reference/Library/VectorDedup/Shared/Model.lean).
Compaction takes the first match directly to settlement. A comparison
refusal leaves both residents in place. A settlement refusal omits the
duplicate that the method consumed. The instruction budget is
`12*n + 10` plus the budgets of the calls reached.

These proofs assume finite ordinary returns for the selected callbacks with
the state and values they hand back on each exit. They give no termination
or functional guarantee for an arbitrary client method. The
[executable proof checks](../../../proofs/lean/checks/Authored.lean)
read the owner and word policies, including refusing and infallible methods.
Native execution, backing addresses and Rust unwinding are separate replay results.

## Read-only deduplication cost

The [typed workloads](cost.vive) export `dedup_words` and
`dedup_owners`. Pass `n, shape, method, spare`. Method 0 compares
complete keys. Method 1 projects the low byte of both tags.
The [shared word comparator](shared-cost.vive) projects those same
bytes through loans. The [common family](workload.vive) fills the
vector, seeds the digest with the call count and folds the survivors in reverse. The counts
below were measured with the earlier clients.

Clang 18.1.3 compiled the checked Vive code and the C++20 `std::unique` plus `vector::erase` counterpart using `-O3 -march=x86-64-v3`. The C++ standard library was libstdc++ 14. Each operation was measured around the actual library call, including duplicate destruction. Word elements were 8 bytes and both owning descriptors were 16 bytes. The five input shapes cover distinct values, one equal run, runs of four, alternating values, and distinct values with the same low-byte projection. Both programs produced the same 140 digests per payload. A separate C++ control verified the surviving original owner addresses and unchanged vector backing. The 160 Callgrind profiles include 80 independently matched caller-to-region edges.

At 65,536 elements with ordinary equality, distinct words used 1,048,594 Vive instructions and 524,292 Clang++ instructions. One equal word run used 524,318 and 524,301. For owned values, the distinct case used 2,097,174 and 2,559,993, and the single equal run used 9,043,739 and 10,575,606. These are scoped instruction counts. [All 40 measured cells](results/clang-unique.tsv) · [C++ predicate requirements](https://eel.is/c++draft/algorithms.requirements) · [C++ unique specification](https://eel.is/c++draft/alg.unique)
