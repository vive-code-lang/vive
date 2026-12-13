# Hash map filtering

The filter owns its open-addressed table until close. Each visit hands the caller an exclusive value and lends the resident key. The caller can restore that value, supply a replacement, or extract the original key and value. Closing early leaves unvisited entries intact. After extraction, the cursor revisits the original bucket because backshifting may have moved its successor there.

With the Core compiler at `943f4c94`, Rust 1.88 supplied independent retain and extract results for 1,616 cases per element type. The native observer followed 16,175 original key borrows, 1,929 backshifts and 36,038 owner releases. Four malformed clients were rejected. The mandatory-value fixture kept its original obligation through close and a later allocation in 303 histories. [Rust comparison](check.py) · [Mandatory values](held_check.py) · [Reference transfer equations](Filter.lean)

At 65,536 dense word entries, extracting half took 4,412,065 instructions versus 7,199,878 in Clang++ `std::unordered_map`. Keeping every entry took 1,966,134 versus 655,391. The measured region excludes table construction and destruction. The full table includes both dense and sparse reservations and partial extraction. [Instruction counts](results/clang-filter.tsv)

## Run a filter

The [word](word.vive) and [owner](owner.vive) clients instantiate one
[visit loop](workload.vive). Both use the same [setup and draining
code](setup.vive) as the mutable iterator. The [cost region](cost.vive)
has separate [word](cost_word.vive) and [owner](cost_owner.vive) entries.
From the repository root, run

```sh
./vive run core/bench/map-filter/owner.vive map_filter_trace 0 6 11 2 4 0 1
```

This starts with reserve 0 and inserts six pairs with key salt 11.
Predicate 2 selects even IDs. The removal limit is 4 and change 0
keeps the original values. Report 1 returns the removed-ID mask
`21`, with bits 0, 2 and 4 set. Reports 0, 2 and 3 give the visited,
changed and remaining masks. Report 4 says whether a replacement
allocation was refused. See [the typed visit helpers](../../std/map.md#edit-or-extract-a-pair)
for how to keep or extract a resident.

## Replay the allocation and key histories

From a built `core/` checkout, select Rust 1.88.0 with `RUSTC` and a C compiler with address and undefined-behavior sanitizers with `CC`. Use fresh output directories.

```sh
out=$(mktemp -d)
lake env lean bench/map-filter/Filter.lean
python3 bench/map-filter/check.py "$out/filter" "$PWD"
python3 bench/map-filter/held_check.py "$out/held" "$PWD"
```

The [filter comparison](check.py) resolves the six observed workers together in the issuer’s Lake environment. It checks the borrowed key’s address, the probe chain for each remaining entry and the releases in both the original and instrumented runs. Word keys use the high bits of the placement digest. Owner keys use the low bits. The [mandatory-value check](held_check.py) covers an empty map, growth on first insertion and refusal while a value still needs settlement.

The [mandatory-value client](held.vive) keeps an extracted or replaced
duty alive across a close and a later insertion. The [shared settlement
helpers](duty.vive) use `map_try_insert`. On refusal they settle the
offered duty and retain the original residents. The consuming iterator
transfers each remaining duty for explicit settlement. From the repository root,
run `./vive run core/bench/map-filter/held.vive held_filter 3 2 1`.
The result `87` counts all three original duties (1 + 2 + 3), the
replacement (48) and the later offer (33).

For the registered instruction comparison, follow the [collection setup](../collections/README.md#check-the-operation) and run `python3 bench/map-filter/measure.py . ISSUER OUT/cost` with Clang 18, Clang++ 18 and Valgrind. Use absolute paths for the issuer and output.

The profiler resolves the filter symbol from the emitted interface and
outlines that worker for the isolated count. It checks the count against
the call edge in the whole run.
