# B-tree keys ordered by priority

Use `btree-split-midpoint` to measure splitting an ordered map and consuming the resulting trees. The case definition also includes append with interleaved or equal keys. The priority-key client below checks ownership when the comparison ignores a field. [Run a collection comparison](../collections/README.md#measure-a-change) · [Case definition](../../../benchmarks/cases/stdlib/ordered/std_btree_bulk/case.toml)

The map and set compare keys through shared references under `K:ord`. The fixture stores a resource whose priority is its only comparison field. Each incoming key, resident key and search key owns a different allocated payload and must be settled explicitly. Equal-priority insertions preserve the resident, and a lookup or removal can use a fresh key of the same priority. [Vive client](keys.vive)

The two workloads compare against Rust 1.88’s `BTreeMap` and `BTreeSet` and an independent sorted Python model. The Rust key implements equality and ordering by priority. It owns its payload and implements neither cloning nor hashing. On a duplicate, the set control uses a lookup to preserve the incoming key for the same observation. The runner checks the order in which each payload allocation is released and tests allocation refusal at every observed allocation on selected sizes. [Rust control](stock.rs) · [Allocation and value checks](check.py)

From `core/`, build `vive` and `nativeC`, then run `python3 bench/btree-order/check.py --sanitize`.

The recovered-entry workload uses an independently owned key and value for every binding and a separately allocated equal candidate. It inspects the key in the occupied or vacant ticket, settles the returned candidate on a hit, then replaces, restores, inserts or cancels. Allocation-denial histories also retry growth. The stock Rust control retains its incoming object with `get_key_value` and `get_mut`. A separate `entry` control observes the two candidate scalars before giving the key to Rust. Both drain the map in key order. [Recovery suite](recover_check.py) · [Complete entry workload](recovery_measure.py)


From `core/`, run `python3 bench/btree-order/recover_check.py --sanitize` to check custody and allocation refusal. To reproduce the release workloads, run `CC=clang-18 RUSTC=rustc python3 bench/btree-order/recovery_measure.py --out /tmp/vive-entry-recovery --cpu <free-cpu>`. Omit `--cpu` to check every digest without timing.

The recorded native cohort used Clang 18 and Rust 1.88 on x86-64-v3, with the same C clock driver for all three implementations. Each sample includes construction, all visits and an ascending drain. The two shapes use ascending construction and visits, or descending construction and an affine permutation of the visit keys. Each cell retains all six arm orders. Every admitted child had zero SMT-sibling busy ticks and at least 98% CPU time relative to wall time. Ratios are paired Vive time divided by Rust time. [Native measurements](results/entry-recovery.tsv)

## Replacing a resident set key

The set fixture compares `btree_set_replace` with Rust 1.88's `BTreeSet::replace` and a sorted model. Equal keys own distinct payload allocations. Returning the former resident, inserting a new key and returning a refused candidate each have a different observable result. Some callers keep the returned owner across a pop and reinsertion before settling it. The map fixture replaces a key while retaining a separately owned value. Each host compiler passed 1,168 set histories, 3,932 set allocation histories including 216 retries, 32 map histories and 256 map allocation histories. The checker rejects discarding a mandatory result, forging it, and mutating a borrowed set. [Rust ownership control](replace.rs) · [Conformance and refusal cases](check_replace.py)

In a separate native probe on each compiler, 1,290 equal replacements exchanged the original pointers at the same slot without allocating, releasing the value, changing the node links or resizing storage. The Lean lemmas show that the Reference indexed put succeeds at the in-bounds cell vacated by a take, and equal-priority replacement preserves every projected priority. These results assume a valid occupied slot and an ordering consistent with equality. The full B-tree algorithm is exercised by the native and Reference tests. [Lean lemmas](Replace.lean)

The measured lifecycle builds 4,096 or 65,536 keys by alternating ends, executes the visits, and drains the set. Each key owns one eight-byte allocation. The four arms are direct replacement and take followed by insertion in each language. Clang 18.1.3 and Rust 1.88.0 used x86-64-v3 and the same C driver. We retained eight order-balanced groups in each of 20 cells, or 160 of 176 attempted groups. The 640 accepted children ran with at least 99.67% CPU time relative to wall time and zero sampled busy ticks on their SMT sibling. Each pair below gives paired median time ratios for driver-first and kernel-first linking. [All ratios, quartiles and median times](results/set-replace.tsv) · [Allocation counts](results/set-replace-allocations.tsv)

| Lifecycle at 65,536 keys | Vive direct / Rust direct | Vive direct / Vive take and insert |
|---|---:|---:|
| Build and drain only | 1.446 / 1.418 | 1.008 / 1.028 |
| Permuted hits | 1.649 / 1.580 | 0.636 / 0.648 |
| Same resident each time | 1.472 / 1.451 | 0.731 / 0.728 |
| New keys | 1.254 / 1.214 | 0.892 / 0.885 |
| Alternating hits and misses | 1.631 / 1.514 | 0.761 / 0.729 |

From `core/`, run `python3 bench/btree-order/check_replace.py --sanitize` and `lake env lean bench/btree-order/Replace.lean`. To reproduce the release workloads, select Rust 1.88 with `RUSTC` and Clang 18 with `CC`, then run `python3 bench/btree-order/measure_replace.py --out /tmp/vive-set-replace --cpu <free-cpu>`. Omitting `--cpu` runs the digest and allocation controls alone.

The Rust method census covers all 26 stable inherent `BTreeSet` methods in 1.88. It distinguishes directly implemented methods, methods with a narrower query or ownership interface, and operations expressible through another method. An explicit ascending predicate walk supports retain. The checked set split accepts a borrowed key of the same type. Append admits keys whose duplicate representative can be settled implicitly. Trait methods and methods on iterator types are outside this census. [Operation-by-operation comparison](results/rust-btreeset-1.88.tsv)

## Splitting at a borrowed key

`btree_split_off` and `btree_set_split_off` leave keys below the query in the input and return an independent tree containing keys at or above it. The search and reservation complete before any resident moves. A split with one empty side can transfer the original arena wholesale. An interior split retains the larger partition in that arena and moves the smaller partition's original keys and values. Both outputs can accept new insertions independently. The query has type `ref<K>`. Rust also permits a distinct borrowed query type.

On the `36797820` receiver, the Rust 1.88 and sanitizer builds agreed on 570 map and 570 set histories. Of the allocation failures injected after constructing the input, all 216 per collection returned the complete original tree. The owning receiver checked each resident's original allocation identity and destruction order. The reference interpreter matched 72 selected cases. Another 52 endpoint/refill cases covered 368 allocation-denial histories and 33 reference observations. [Owning Rust and native receiver](check_split_off.py) · [Independent refill checks](check_split_refill.py)

The first same-worker elapsed run uses the actual 36797820 compiler and library on a Xeon Platinum 8573C. Splitting 16,384 map entries inserted in permuted order at the middle took 496–498 µs in Vive, 2.8–3.1 µs in Rust, and 274 µs with Clang++ node handles. At 65,536 map entries, splitting off the upper three quarters took 927–935 µs versus 12.0–12.3 µs for Rust and 491 µs for Clang++. The Vive arena moves the smaller partition one resident at a time. Rust can detach tree nodes. Each of the 56 cells has eight admitted pairs over two executable layouts. Setup and the complete readback of both independent trees are outside the measured interval. [Paired elapsed times](results/split-off-elapsed.tsv) · [Subjects and controls](split_perf.py)

The packed smaller partition at `9ce86ef2` puts each moved original directly into its final slot and builds that partition’s node index once. Original Rust and sanitizer histories still agree for all 570 maps and 570 sets. Each collector preserved the original tree on all 216 construction refusals. Fifty-two endpoint/refill cases checked both capacities, with 368 injected allocation histories and 33 reference observations.

On the same Xeon Platinum 8573C, this version took 327–328 µs for the 16,384-key map midpoint versus 498–499 µs for the preceding Vive. Clang++ took 276 µs and Rust took 3.0 µs in the first layout. The 65,536-key map quarter split took 595–597 µs versus 926–937 µs for preceding Vive, 495 µs for Clang++ and 12.0 µs for Rust. The one-key lower set took 615–621 ns against 583–596 ns for preceding Vive. The two layouts filled 84 cells with 672 admitted pairs from 672 attempts. Minimum admitted CPU/wall was 0.9983 with no parked-sibling ticks. Vive still removes keys individually from the original node index. [Packed split, both layouts](results/split-off-packed-elapsed.tsv)


### Choosing the partition strategy

The ranked implementation at `d081923b` counts complete subtrees instead of visiting every key to choose which side moves. Compared with packed `9ce86ef2`, a 16,384-key all-upper map split fell from 127–129 ns to 55 ns. The mixed midpoint improved by about 1–2%, while the sorted 65,536-key quarter took about 5% longer. [Rank versus packed split, Rust and Clang++](results/split-off-rank-elapsed.tsv)

A one-walk partition at `bc049500` reuses the new node arena for its traversal stack and builds a dense index for each side. On a 16,384-key mixed map midpoint it took 197–198 µs versus 322–324 µs for rank. At the sorted 65,536-key quarter it took 652–660 µs versus 631–641 µs. Each implementation filled 84 elapsed cells on the same Xeon Platinum 8573C, with eight matched pairs per cell. [One walk versus rank, Rust and Clang++](results/split-off-linear-elapsed.tsv)

The crossover study compared both implementations with the earlier packed operation and Rust 1.88 on 38 map/set inputs. It crossed map sizes 4,096 and 65,536 with seven pivots and two insertion orders, plus 16,384-key sets with five pivots and two orders. For every tested central pivot from three eighths through five eighths, the one-walk path beat both earlier Vive implementations in both layouts. Eighth splits lost. Quarter results depended on insertion order. All 1,824 pairs passed across 228 cells, with zero parked-sibling ticks. [Full crossover table](results/split-off-partitions.tsv)

Based on these measurements, `3690cc35` uses the one-walk path when the smaller side holds at least 64 entries and reaches three times the number of complete groups of eight in the map. Smaller partitions use repeated ordered removal and move only the shorter side. Per collection, the selected source matched 570 Rust histories, 36 reference observations, 72 original-tree allocation refusals, and 48 larger identity checks with 144 forced refusals. The larger cases observed 20,624 original map allocations and 10,336 original set allocations in all. The timings above measure the individual strategy donors; the complete selected dispatch has passed its native output controls.

## Appending ordered collections

`btree_append` and `btree_set_append` merge both inputs in ascending key order and leave the source empty. Two nonempty trees reserve one output arena before consuming the inputs. If that reservation refuses, both inputs retain all original residents. When equal keys occur, the original source key and value survive; the displaced destination pair is settled. The checker requires an implicit disposer and excludes passing the same tree twice. An empty source costs no allocation. An empty destination can take over the whole source.

On the integrated `26b8ef6c` source, each collection agreed with Rust 1.88 on 280 cases, including equal keys with distinct boxed payloads. Denying every output allocation returned both original collections in 144 cases per kind. The small normal traces accounted for 992 original map key/value boxes and 496 original set key boxes. Each collection also passed 27 reference traces. The checker and native exporter rejected both an aliased input and a key with an unsettled duplicate duty. [Rust comparison and original release traces](check_append.py) · [Owning workloads](append.vive)

On a Xeon Platinum 8573C, appending interleaved 16,384-entry maps took 582–583 µs in Vive, 457–459 µs in Rust 1.88, and 694–695 µs with the Clang++ node-transfer control. The corresponding set took 589–593 µs in Vive and 237–241 µs in Rust. With identical map keys, Vive took 388–390 µs and Rust took 301 µs. Appending one source entry to a 65,536-entry map took 708–713 µs in Vive and 1,017–1,020 µs in Rust. Tree construction and disposal fall outside the interval. The measured Vive library is `b30c158c`. Every one of the 72 cells admitted eight paired samples across two link layouts. [Per-cell times and paired ratios](results/append-elapsed.tsv)

The preserving library `375b87a0` reran the 280 map and 280 set histories with the public slice compiler `36fcf7a4`. Each kind reproduced 27 reference traces and all 144 unchanged-input allocation refusals.
