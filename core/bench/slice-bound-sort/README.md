# Scoped mutable slice sorting

`slice_sort_unstable_by<P,T>` sorts either child lent by `split.call`. The caller supplies a shared policy. Its comparison method borrows both residents and returns an opaque `Ordering`. A comparator may refuse after some swaps. Every original element stays in the selected child, and its sibling retains its original order. A read view of the child must end before a swap and cannot escape the callback. [Algorithm](../../std/slice_unstable_by.vive) · [Ordering](../../std/ordering.vive) · [Owning receiver](owners.vive)

In a logical callback, call `slice_sort_unstable_by(edit child, policy)?`
or `slice_sort_by(edit child, policy)?`. Both take `child:mutslice<T>`
and a shared `policy:&P`. Rank selection and cached key sorting use
the same input modes. To compare a pair without sorting, use
`slice_view_order_code_at(data, policy, i, j)?` with a shared `data:T[]`.
The codes for less, equal and greater are 0, 1 and 2.

For example, a descending comparator can reverse the shared inputs to
`order_refs`.

<!-- vive:check -->
```vive
import std.ordering (Ordering, order_refs)
import std.slice_order_by (compare_by)
import std.slice_stable_by (slice_sort_by)

record Descending
fn compare(policy:&Descending, left right:&word) -> result:Ordering
  return order_refs(right, left)?
bind compare_by<Descending,word> compare

fn reorder(edit child sibling:mutslice<word>, policy:&Descending)
  slice_sort_by(edit child, policy)?
```

Pass `reorder` to `split.call(reorder, vec, 3, policy)?` to sort the
first three words. On `[1 3 2 7]` the result is `[3 2 1 7]`.

## Run the word comparison

The [word probe](probe.vive) defines both the untimed and measured entries.
[The profiler](profile.py) calls `measured_ascending` and
`measured_descending`. Their inner clock covers the split and sort.
The whole-call measurement includes constructing and draining the vector.

From `core/`, run `lake build vive nativeC nativeOwn referenceCases loopPlans` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
python3 bench/slice-bound-sort/check_words.py --issuer "$PWD" --out "$out/words"
```

At `8a754a95`, 3,264 owning Rust/Vive histories include 648 comparator refusals and 704 invalid cuts. Across 112,256 observations of original allocations, the receiver found no lost owner or allocation during the sort. On 86 refusals the selected child had already changed order. The Reference machine ran 128 of these histories. The word receiver at `f3043df7` covered 1,380 histories, including 100 with 65,536 elements, and 160 Reference histories. The checker rejected an escaping view and a write while the read view was live. [Owning comparison](check_owners.py) · [Word comparison](check_words.py) · [Rejected callers](rejected)

Rust 1.88 also called the Vive implementation through generated owning bindings. A safe Rust client creates a vector, pushes, sorts one child and pops every value. The optimized and fatal-sanitizer providers each passed 312 Rust comparisons, including rejected cuts. Two cases move a populated vector to another thread and exercise the generated destructor there. The measured native `Words` control was 24 bytes with 8-byte alignment on this target. [Vive entry points](host.vive) · [Rust client](host_client.rs) · [Native build and run](check_host.py)

The following medians cover sorting only on one Intel Xeon Platinum 8573C core. Each of the two code layouts had eight admitted Rust/Vive pairs. The 112 admitted pairs had zero sibling ticks. Both implementations consumed the same data, and construction and drain were outside the timer. These figures describe the `f3043df7` workload and the sorter at `8a754a95`. [Timed receiver](prepare_clock.py) · [Instruction receiver](profile.py)

| Input, 65,536 words | Vive time across layouts | Rust time across layouts |
| --- | ---: | ---: |
| Ascending | 88.5–117.5 µs | 22.3 µs |
| Descending | 98.7–99.1 µs | 32.9–54.8 µs |
| 97 distinct keys | 1.381–1.398 ms | 0.364–0.365 ms |
| Full-width permutation | 2.968–3.006 ms | 0.975–0.977 ms |
| Adjacent swaps every 32 positions | 1.458–1.461 ms | 0.684–0.699 ms |

Run `check_words.py`, `check_owners.py` or `check_host.py` with `--issuer <built-core> --out <new-directory>`. The word and owner probes select the issuer's compiled `referenceCases` reader. Use `check_owners.py --stable` for the stable sort. Its `reference-fallback.tsv` lists the denied allocation attempt before the status and digest. Reference checks that this zero-based attempt was the last one made by the sort.

In the [resident client](owners.vive), a refused comparison can leave
the selected child partially sorted. Both outcomes pass the restored vector
to the same drain. Projected keys have separate allocations. The explicit
settlement handler consumes its key even when it refuses.

## Declared element order

Import [slice_natural_order.vive](../../std/slice_natural_order.vive) for `slice_sort`, `slice_sort_unstable` and `slice_select_nth_unstable`. All three use the element type’s declared order. Stable sorting preserves ties. Selection places the requested rank inside its existing child and refuses an out-of-range rank before touching the child. A projected order can omit an owning payload. The complete resident moves with its payload.

[check_natural.py](check_natural.py) compares each operation with Rust 1.88, then checks original allocations, sibling order, invalid ranks and denied scratch allocations in ordinary and sanitized native runs. [natural-order.vive](natural-order.vive) is a small executable example.

At [9f85b1886](https://github.com/vive-code-lang/vive/commit/9f85b1886fbfb5eaeafc2221e5bdd822f1d0690b), 1,390 M5 histories observed 48,460 original resident identities. Stable and unstable sorting each ran 240 accepted and 90 invalid cases. Rank selection ran 400 accepted and 330 invalid cases. All 12 input, oracle, native and scratch-refusal tables matched the saved C79 run byte for byte. Restoring the evidence also reproduced all 15 archived members. [Raw results](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-natural-slice-order-20261107.tar.gz)


## Adaptive sorting and selecting a rank

The later sorter at `5f78bd93` spends eight initial swaps and earns one per sixteen positions during an insertion pass. This repairs sparse inversions across an otherwise ordered range and limits the work spent on random input. A descending sample lets the sorter reverse a nearly reversed range before attempting that repair. The ordinary fallback uses a median-of-three pivot, one partition per equal band, and a heap when its depth budget runs out.

On the same 65,536-word nearly ascending input, sorting in descending order took 1,132,786 instructions with orientation sampling and 29,492,262 before it. Ascending sorting took 1,079,397 versus 1,079,382. The two word directions and five input families passed 1,380 native/stock cases, and the owning receiver passed all 3,264 histories on the checked-swap compiler `5c73775c`. These counters belong to that compiler and these exact sources. The elapsed table above uses the older sorter and compiler.

`slice_select_nth_unstable_by<P,T>` partitions a child at a relative rank. A single borrowed scan finds an endpoint rank with at most one swap. For an interior rank, the algorithm charges median-of-three partitions against a linear budget. After that it selects a pivot from the medians of five-element groups. A small partition finishes by insertion. The pivot remains at the requested index; Rust also returns three mutable borrows. [Implementation](../../std/slice_unstable_by.vive) · [Safe Rust caller](host_client.rs)

The Rust client compared complete word membership, the pivot, both partition boundaries and the untouched sibling in 2,180 histories. The release and sanitized owning providers passed every case. The endpoint receiver also covered 4,232 histories with mandatory payloads, including 1,216 comparator refusals and 1,704 rejected bounds. All 161,136 observations of original allocations remained accounted for; no selection allocated. The Reference machine checked 42 cases. On the ordinary caller coverage run, the final endpoint candidate executed the grouped fallback 575 times. [Owning allocator and Rust oracle](check_select_owners.py)

With 65,536 full-width permuted words, selecting either endpoint went from 3.23M/8.29M instructions to 0.852M for either endpoint. Rust used 0.377M. At the median, the earlier comparator selection needed 8.30M instructions versus Rust's 1.09M. This receiver includes the public owning call in the interval and keeps input creation, argument parsing, drain and membership validation outside. [Rank cost receiver](profile_select.py)

The adaptive sorter at `5f78bd93` also ran on one Xeon Platinum 8573C core using compiler `5c73775c`. Each median below summarizes eight admitted native/Rust pairs in one of two code layouts. Across all fourteen cells there were 112 admitted pairs, zero sibling ticks, and minimum subject CPU/wall time of 0.9974. The near input swaps adjacent pairs at regular intervals. Both directions use the same input bytes. [Timing receiver](prepare_clock.py)

| Input and direction | Vive, range of layout medians | Rust 1.88, range of layout medians |
| --- | ---: | ---: |
| Near, 65,536 ascending | 57.96–62.34 µs | 680.73–695.22 µs |
| Near, 65,536 descending | 69.07–70.23 µs | 898.90–920.83 µs |
| Near, 4,096 ascending | 3.65–4.04 µs | 31.34–31.96 µs |
| Near, 4,096 descending | 4.29–4.38 µs | 37.87–38.22 µs |
| Permuted, 65,536 ascending | 2.029–2.055 ms | 0.974–0.980 ms |
| 97 keys, 65,536 ascending | 1.264–1.305 ms | 0.365–0.366 ms |
| Presorted, 65,536 ascending | 88.08–88.13 µs | 22.25–22.34 µs |

## Stable comparator sorting

`slice_sort_by<P,T>` keeps equal residents in encounter order. It recognizes one monotone run or merges two natural runs directly. To preserve ties, it reverses a descending run only when every adjacent comparison is strict. For longer disordered inputs, two word arrays hold original indices. All comparator calls finish before the algorithm applies that permutation to the residents. For up to 16 residents, or if either allocation fails, the sort merges in place.

The merge skips empty runs and already ordered boundaries. Two out-of-order singleton runs need one swap. If the entire right run precedes the left run, the merge rotates the two runs. Otherwise it splits the longer run at its midpoint and finds the other cut by binary search. Equal residents from the left run always precede those from the right. To rotate two adjacent blocks, the algorithm reverses each block and then their union. A block of two or three needs one endpoint swap. Longer reversals use `slice_reverse_mut(edit child[first,count])?`. These rotations can precede a comparator refusal. [Checked sort](../../std/slice_stable_by.vive)

The safe Rust client at `af53ac17` compared all tagged elements and their equal-key order in 780 histories on each of the optimized and sanitized providers. The owning receiver at `5031318a` added an input with one rising and one falling run. It covered 4,080 histories, 810 comparator refusals and 880 invalid cuts, accounting for 140,320 original allocations. The native allocator then refused each scratch allocation across 104 additional histories. Those included 20 two-run sorts, 20 comparator refusals and 9,260 original owners. The Reference machine matched all 128 ordinary and 16 injected histories, including the native allocation attempt and the final observed order. [Owning receiver](check_owners.py) · [Rust client](host_client.rs)

The table counts Callgrind instructions during the generated owning call, in millions, at 65,536 tagged words in ascending output order. All runs used the same Rust 1.88 stock client and the same generated-input definitions. The first Vive implementation merged all runs in place. The natural-run sorter uses the scoped implementation at `af53ac17`. [Counter receiver](profile_select.py) · [Tagged inputs](stable_meter.rs)

| Input | In-place Vive | Natural-run Vive | Rust |
| --- | ---: | ---: | ---: |
| Presorted | 1.05 | 1.18 | 0.72 |
| Reverse | 29.85 | 1.24 | 0.77 |
| 97 keys | 131.67 | 41.01 | 11.29 |
| Full-width shuffle | 208.13 | 41.61 | 23.22 |
| Rising then falling | 39.09 | 5.88 | 2.97 |
| All equal | 1.05 | 1.18 | 0.72 |

## Cached key sorting

`slice_sort_by_cached_key<P,T,K>` borrows each selected resident once to project its key. It skips projection for empty and singleton children. A sorted run needs no permutation and a strictly descending run can be reversed. For mixed keys, the stable permutation is computed from the cache and applied directly to the original child. Either a failed projection or a refused scratch allocation preserves the original order. [Checked API](../../std/slice_stable_by.vive) · [Stable key permutation](../../std/stable_sort.vive)

The child determines the element type `T` and the policy determines `P`.
Neither slot determines the projected key type `K`, so give the generic
sorter all three type arguments. For word keys, call
`slice_sort_by_cached_word_key(..)?` with places named `child` and `policy`.
That wrapper supplies `word` and infers both other types.

`slice_sort_by_cached_key_with_settlement<P,T,K>` supports a projected key with a mandatory disposal duty. Both outcomes of the policy’s settlement method consume its key. Vive settles every acquired key before applying the permutation. If settlement declines, it still settles the remaining keys and returns the original residents in their original order. The implicit-disposal path rejects the same mandatory key during checking and native export. [Owning receiver](owners.vive) · [Rejected implicit disposal](cached-key-rejection.vive)

At `6f3b6d8b`, both key paths matched Rust 1.88 in 3,080 original owning histories each. Those included 590 projection refusals, 680 invalid cuts and 125,320 original-owner observations. The native receiver recorded 38,760 projection calls and 38,170 separate key releases per cohort. It denied 414 actual allocations on each path. Each denial preserved the original order. Twenty-four denials targeted cache construction, 366 targeted an owning key and 24 targeted sort scratch. The ordinary path matched 24 Reference histories plus 10 denied histories. The explicit path matched 27 plus 10. [Native, Rust and Reference checks](check_cached_owners.py)

The explicit path also refused settlement at selected positions in 270 further histories. It released all 11,970 acquired keys and accounted for all 15,030 original residents. In 180 histories other keys still needed settlement after the refusal. Those cases exercise Vive’s ordinary error semantics. The safe owning Rust client also matched all 780 tagged word histories on release and fatal-sanitizer providers. [Stock Rust key drops](owner_stock.rs) · [Safe client](host_client.rs)

The following Callgrind counts cover the generated owning call on 65,536 tagged words, in millions. The first implementation sorted a cache of key/index records, rebuilt a permutation and then rearranged the originals. The current implementation applies the index permutation directly, without first reordering the key records. It also recognizes monotone keys. [Measurement](profile_select.py) · [Compared intervals](stable_meter.rs)

| Input | First Vive | Current Vive | Rust 1.88 |
| --- | ---: | ---: | ---: |
| Presorted | 1.61 | 0.98 | 2.92 |
| Reverse | 19.94 | 1.04 | 3.29 |
| 97 keys | 30.54 | 22.46 | 20.73 |
| Full-width shuffle | 30.68 | 22.55 | 20.68 |
| Rising then falling | 23.92 | 18.07 | 24.84 |
| All equal | 1.61 | 0.98 | 2.92 |

### Cached word projections

The sort and [edit](../slice-edit/host.vive) providers both export the
[constructor, push and pop](words.vive) for the same owning word vector.
In [host.vive](host.vive), `by_direction` reads and releases its loan of
`HostOrder.reverse` before selecting the order of comparison. The
[direction proof](../../../proofs/lean/ViveProofs/Libraries/Resident/Directional.lean)
recognizes both calls.

The sort provider binds its private projection to
`cache_key`. The Rust caller sees only the public operations in [host.api](host.api).
To compare full output arrays and projection counts, use Clang 18 with
its profiling runtime and `llvm-profdata-18`. The host check records
the selected projection from `vive loops` alongside the emitted provider.

```sh
export CC=clang-18 CXX=clang++-18
python3 bench/slice-bound-sort/check_host.py --issuer "$PWD" --out "$out/provider"
python3 bench/slice-bound-sort/prepare_cached_clock.py --issued "$out/provider" --out "$out/clock"
python3 bench/slice-bound-sort/prepare_cached_clang.py --issued "$out/provider" --original "$out/clock" --out "$out/compare"
```

`slice_sort_by_cached_key<P,T,word>` and `slice_sort_by_cached_key_with_settlement<P,T,word>` select the word planner through a checked `bind` in this module. The public `slice_sort_by_cached_word_key<P,T>` entry forwards to the generic operation. Other ordered keys use the general planner. The sorter projects each resident once in encounter order for a successful sort of two or more elements. Equal keys retain their original order. Projection or scratch-allocation refusal preserves the original residents. [Library entry](../../std/slice_stable_by.vive) · [Full-width keys and refused scratch](check_cached_wide.py)

With compiler `10305f0e`, the ordinary generic word call passed 780 normal histories and 494 physical allocation failures. Compared with the earlier generic planner, 104 of the 780 normal cases saved one allocation. All 1,274 common outcomes and projection counts matched. The explicit-settlement variant passed 420 normal histories and 110 physical refusals. The 530 common histories retained the same outcome and exact projection and settlement sequences. Non-word owning keys also passed the general planner with both implicit disposal and a required settlement method. The owning Rust interface at `0f518994` preserved all 33 complete arrays and their projection counts from the earlier opt-in receiver. [Explicit settlement cases](check_cached_settlement.py) · [Owning key cases](check_cached_owners.py)

The word path accepts a monotone input directly, merges two natural runs when they span the complete input, and otherwise uses stable byte passes over indices. A strictly decreasing run may reverse without reversing equal keys. The final permutation moves the original elements. The word-key receiver at `56673881`, built with the Core sources from public `571193195`, passed 780 normal histories and 494 physical denials in both Clang release and fatal ASan/UBSan builds. Rust, Clang++ and Vive also agreed on all 33 complete output arrays and projection counts across 11 cases, including the untouched prefix of an interior sort. [Full-output driver](prepare_cached_clang.py) · [Owning Rust checks](check_host.py)

The elapsed comparison uses three actual binaries produced by public Core issuer `a2a2968b`. The timed source pins are adaptive `014ce9f9`, radix-only `df0556fd`, and generic `4de33870`. Each cell has eight accepted pairs on one physical Xeon 8573C core with its sibling parked. Input construction and the complete result check are outside the measured sort. These are per-sort medians in milliseconds for two link layouts.

| Input | Adaptive / public generic, first layout | Adaptive / public generic, padded layout |
| --- | ---: | ---: |
| 65,536 shuffled words | 2.110 / 8.307 | 2.055 / 7.881 |
| 65,536 words with 97 keys | 1.225 / 2.657 | 1.228 / 2.610 |
| 65,536 rising then falling | 1.155 / 2.100 | 1.160 / 2.119 |
| Interior shuffled suffix, descending key | 0.943 / 3.853 | 0.949 / 3.591 |
| 4,096 shuffled words | 0.082 / 0.350 | 0.082 / 0.320 |

For the rising/falling input, adaptive versus radix-only measured 1.152 / 2.296 ms and 1.159 / 2.278 ms. Both retained essentially the same throughput on the 97-key and 65,536-word shuffled inputs. At 4,096 shuffled words the paired adaptive/radix-only median ratios were 1.020 and 1.025. Presorted and reverse inputs retained the monotone path. The cohort reached 224 accepted pairs across 28 cells, with 72 pilot processes, 404 pair attempts, minimum admitted CPU/wall 0.9933, and no admitted sibling ticks.

The [current monotone-run qualification](../../../benchmarks/results/2026-11-06-collection-apis/scoped-direction.md) covers two native targets, the original owning and refusal cases, and the effect of executable layout on mixed keys.
