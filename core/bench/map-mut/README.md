# Mutable hash-map iteration

`map_iter_mut` lends the resident key and transfers the value with an entry that owns the table. `map_values_mut` uses the same scan without a key projection. Returning the original or a replacement value restores the bucket. Closing the iterator returns the map with every unvisited entry intact. Both methods have an exact remaining count. Rust permits several disjoint mutable references to remain live while advancing. Vive currently permits one outstanding entry. [Library](../../std/owned_hash_map.vive)

On source `0499782b` with Core `07792f6d`, Rust 1.88 and the release and sanitizer builds agreed across 1,848 cases for each of the word and owning maps. The suite checks unique visits and final payloads independently of each library's hash order. It covers early closure, in-place edits, replacement, sparse storage and both sides of the 64- and 128-entry boundaries. There were 48 induced allocation failures for words, 496 for owners, 61,092 observed owner releases and 30 Reference outcomes. The mandatory-value program ran 32 normal and 176 denied histories, including 24 interruptions and 684 releases. Both the checker and the exporter rejected five invalid clients, including a second advance while the first value was outstanding. Three Lean results cover the original hash/key, restoration of the live count, other buckets and the next occupied position. [Rust comparison](check.py) · [Mandatory value](held.py) · [Rejected clients](refusals.py) · [Reference proofs](Visit.lean)

The selected scan uses `slots.find` from the next physical bucket. We compared it with the filter's original sequential loop, a 64-bit occupancy mask, a direct probe followed by vacancy search, forward scanning without wrap and density selection. On 65,536 word entries with key access, the selected scan raised dense edit instructions from 3.80 to 4.12 million and reduced sparse instructions from 6.16 to 4.77 million. Rust took 2.16 and 2.35 million respectively. The measured regions include the comparison, output record and mutation for each visit. The instruction profiles match their inclusive call edges. [Three-library instruction counts](results/instructions.tsv) · [Candidate comparisons](results/scan-trials.tsv)

We timed the same mutation symbols on fresh maps. Construction, final draining and verification run outside the operation clock. Dense word edits with key access took 534–544 µs against the original Vive scan at 730–737 µs and Rust at 186–190 µs. Sparse keyed word edits took 840–841 µs against the original at 1.30 ms. Dense owning key/value edits took 896–898 µs against Rust at 537–545 µs. Replacing the owning value allocated fresh payloads in all three implementations. The 60 cells use two code placements and also include Clang++ 18 `std::unordered_map`. The ranges quoted here use the paired rows for the specified comparator. [Paired elapsed results](results/elapsed.tsv)

The [word](word.vive) and [owner](owner.vive) clients instantiate the
same [visit and output operations](workload.vive). Each writes the
visited IDs in order, then the final payloads by ID. Construction and
draining share the [filter setup](../map-filter/setup.vive). See
[mutable visits in `std.map`](../../std/map.md#edit-or-extract-a-pair)
to borrow a key or supply a replacement.

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation). Compare each visit and the final contents against the Rust map.

```sh
python3 bench/map-mut/check.py "$PWD" "$(mktemp -d)/mutable-map"
```

The [mandatory-value client](held.vive) restores the original duty if
replacement fails. On success it installs the replacement before
settling the old duty. It shares [construction and settlement](../map-filter/duty.vive)
with the filter client. From the repository root, run
`./vive run core/bench/map-mut/held.vive held_mut 3 2 1`.
The result `35211` is `137 * 257 + 2`. All three original duties
(1 + 2 + 3) and both replacements (65 + 66) contribute to the total.
The last term counts completed visits.

The mandatory-value runner (`held.py`) and refusal runner (`refusals.py`) take the same arguments. Use a new output directory for each. The instruction runner (`cost.py`) also uses Valgrind, Clang 18 and Clang++ 18.

The profiler resolves both visit symbols from the emitted interface. It
outlines each worker and checks its isolated count against the call edge
in the whole run.
