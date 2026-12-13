# Opt-in map and set hash policies

Use `hash-policy-reserved-collisions` to measure a reserved set whose keys all share a digest. The dispersed case changes the hash policy, and the growing case exercises reallocation under the same collisions. [Run a collection comparison](../collections/README.md#measure-a-change) · [Case definition](../../../benchmarks/cases/stdlib/hash/hash_policy_probe/case.toml)

Import [`std.hash_policy`](../../std/hash_policy.vive) to choose a [builder](policies.vive).
The collection owns it. Each lookup borrows the builder and hashes the query.
A directory of chain heads points into a slot arena. Each cell holds the
original pair and its digest. A probe compares keys with matching digests,
and growth reuses the saved digests. Removing a pair frees its slot.

The [set histories](sets.vive) run with either builder. The [word histories](words.vive)
export both set and map queries with the same signature. The benchmark
[entry](../../../benchmarks/cases/stdlib/hash/hash_policy_probe/history.vive)
imports only the set so checking it skips the map histories and their owners.
The [dual history](dual.vive) keeps two builders installed at once.
The clients import the builder types by name. In `vive loops`, select
`policy_set_get<word,RotateBuilder>` for `rotate_set` or
`policy_find<word,word,RotateBuilder>` for `simultaneous_history`.
The [constructor](constructor.vive) retries with the returned builder.
The [owning cases](owners.vive) lend `box(i)?` to each lookup. The caller
frees the query before reading the original key or value.
[Churn](churn.vive) refills holes and drains the remaining entries.

## Check a policy

From `core/` on x86-64 Linux, select Rust 1.88.0 and a C compiler with address and undefined behavior sanitizers. For example, to check the owning set with GCC, choose a new output directory and run

```sh
lake build vive nativeC referenceCases
CC=gcc RUSTC=rustc python3 bench/hash-bound/check_owners.py --issuer . --collection set --out /tmp/policy-set
```

The [shared reader](../../tests/integration/ReferenceCases.lean) loads the program once and replays the cases saved in `reference.tsv`. Each call gets fresh storage and 3,500,000 steps. For constructor and owner cases, the number before the expected digest is the allocation attempt to deny. The value 1,000,000 means no denial. Every case must succeed with the expected digest, release all owners and leave no elements held. Read `qualification.json` for the source and compiler revisions and the case counts.

## Earlier measurements

At `7b4ae56b`, 672 word histories and 66 owning map/set histories qualified against Rust 1.88 and fatal native sanitizers. In the owning cases, 30 physically denied insertions preserved the incoming offers. Sixty interleavings separately exercised two live policies. The Reference interpreter checked 64 word histories, all 66 owning histories and 16 interleavings. The checker rejected a crossed nominal builder and a returned value loan tied to the query. [Word histories](check.py) · [Owning histories](check_owners.py) · [Interleaved policies](check_dual.py)

The constructor receiver at `1a98cbc5` denies each of the four physical backing allocations and retries with the returned builder. Across both families this gave 30 normal constructions and 96 refused constructions. The original salt allocation was released exactly once at collection drop. All 126 outcomes matched Reference, and a stock Rust constructor supplied the installed-builder fingerprint and minimum capacity. A separate 240-history comparison reserved space, removed alternating residents, reused the holes and drained the survivors across as many as seven waves. Both Rust and Vive made zero post-reserve allocation attempts for dispersed hashes, a single digest, and four digest groups. [Constructor and retry](check_constructor.py) · [Reserved churn](check_churn.py)

The default map source is identical to the sealed `0473353f` file. With the same client path and compiler, opt-in placement took 74.146 million compiler instructions against 74.140 million for the original file and 90.154 million for the inline proposal. Original and opt-in placement produced identical C (13,765 bytes) and identical optimized objects (3,392 bytes).

The following Callgrind counts cover the entire history, including setup, lookups and removal. They use `7b4ae56b` and the same Rust 1.88 controls. The associated intervals are instruction counts, not elapsed timing.

| Collection and input | Vive instructions | Rust instructions |
| --- | ---: | ---: |
| Map, 4,096 dispersed keys | 5,934,827 | 4,482,451 |
| Set, 4,096 dispersed keys | 3,896,360 | 2,369,726 |
| Map, 256 keys with one digest | 1,835,587 | 1,600,259 |
| Set, 256 keys with one digest | 1,643,447 | 1,519,469 |

## Lazy and reserved construction

On the library source `e2d4c4c9`, the same Rust and Vive clients exercised each history with and without preallocation. Reserving space reduced the instruction count in all eight implementations compared below. Rust used fewer instructions for every history. The interval includes setup, lookups, and removal. The driver verifies the final digest before recording Callgrind guest instructions. [Reproduce the comparison](profile.py)

| Collection and input | Vive, lazy | Rust, lazy | Vive, reserved | Rust, reserved |
| --- | ---: | ---: | ---: | ---: |
| Map, 4,096 dispersed keys | 5,914,542 | 4,490,280 | 5,378,428 | 3,894,722 |
| Map, 256 keys with one digest | 1,835,587 | 1,612,415 | 1,829,420 | 1,386,320 |
| Set, 4,096 dispersed keys | 3,876,075 | 2,373,434 | 3,456,188 | 1,781,063 |
| Set, 256 keys with one digest | 1,643,447 | 1,519,474 | 1,636,623 | 1,326,260 |

## Clang++ flat and node tables

From `core/`, run `CC=clang-18 python3 bench/hash-bound/profile.py --clang . /tmp/vive-hash-policy`. The first positional argument is the Core checkout containing `.lake/build/bin/nativeC` and `runtime/`; the second is the output directory. Choose a new output directory; the runner creates it. The run requires Valgrind/Callgrind, the compiler named by `CC`, Clang++ (or `CXX`) and Boost headers. Omit `--clang` and set `RUSTC` for the Rust comparison. The Clang mode compares the same whole map/set history against GNU standard unordered collections and Boost flat collections. The shared C driver brackets the call, including construction, growth, lookup, removal and destruction. Both C++ containers own the same hash salt and map payloads. C++ reserve receives the total required capacity. Vive reserve receives the additional capacity.

Clang 18.1.3 compiled all three arms at `-O3 -march=x86-64-v3`, using Boost 1.83 and libstdc++ on x86-64 Linux. All 672 ordinary histories and all eight profiled outputs agreed on source `5f1f3995`. Counts are Callgrind guest instructions.

| Collection and keys | Initial capacity | Vive | GNU std | Boost flat |
| --- | --- | ---: | ---: | ---: |
| Map, 4,096 dispersed | 0 | 5,914,542 | 7,385,939 | 4,556,862 |
| Map, 4,096 dispersed | 4,096 | 5,378,428 | 7,003,328 | 3,984,490 |
| Map, 256 / one digest | 0 | 1,835,587 | 501,449 | 1,182,601 |
| Map, 256 / one digest | 256 | 1,829,420 | 435,656 | 1,074,932 |
| Set, 4,096 dispersed | 0 | 3,876,075 | 4,907,867 | 2,043,436 |
| Set, 4,096 dispersed | 4,096 | 3,456,188 | 4,435,244 | 1,535,108 |
| Set, 256 / one digest | 0 | 1,643,447 | 342,375 | 899,902 |
| Set, 256 / one digest | 256 | 1,636,623 | 309,793 | 811,685 |

## Dense policy chains

The opt-in implementation stores original keys, values and cached digests in one slot arena. Its directory holds chain heads, next links and a free list. The library at `e69aebe3` preserved the relative order of colliding keys when growing. The owning growth histories are from `62100895`.

New entries now become bucket heads. Rehash walks each old chain once and prepends its residents to their new buckets using their cached digests. An immediate duplicate finds the new head in one comparison. The [collision study](https://github.com/vive-code-lang/vive/blob/8a099ba22b144bcce3732fd9133c9603e8d33930/benchmarks/studies/stdlib/hash_policies/RESULTS.md) measures how insertion order and rehash order together affect the subsequent lookup and removal history.

The normal 3b8 compiler issued all four Vive entry points. All 672 complete ordinary histories agreed with both Clang++ containers. The constructor, two-policy, owner and churn receivers also passed. There were 48 forced constructor refusals/retries, 24 physical insert refusals returning the original offers, and 240 reserved churn histories with zero allocations during churn.

Clang 18.1.3 compiled all arms at `-O3 -march=x86-64-v3` on an Intel Xeon Platinum 8573C. Each of 12 balanced blocks ran all eight workloads and all four providers, for 384 processes and 18,432 timed histories. Entries below are median microseconds per whole history.

| Collection and keys | Initial capacity | Earlier Vive | Dense Vive | GNU std | Boost flat |
| --- | ---: | ---: | ---: | ---: | ---: |
| Map, 4,096 dispersed | 0 | 908.0 | 401.4 | 707.3 | 486.5 |
| Map, 4,096 dispersed | 4,096 | 681.0 | 426.0 | 624.1 | 317.8 |
| Map, 256 / one digest | 0 | 200.0 | 155.3 | 92.1 | 98.8 |
| Map, 256 / one digest | 256 | 198.0 | 153.6 | 77.2 | 88.1 |
| Set, 4,096 dispersed | 0 | 766.9 | 396.1 | 540.1 | 250.2 |
| Set, 4,096 dispersed | 4,096 | 618.3 | 353.3 | 462.4 | 177.4 |
| Set, 256 / one digest | 0 | 185.3 | 142.8 | 73.0 | 78.7 |
| Set, 256 / one digest | 256 | 184.5 | 141.4 | 64.6 | 68.9 |
