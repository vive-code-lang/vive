# Ordering records with unsettled payloads

The [client](records.vive) sorts, selects and searches records by a declared priority. Each record owns a two-word allocation and requires explicit settlement. Equal priorities have different owner IDs. A binary search returns the first equal priority or its insertion position. The sort leaves tie order unspecified.

The [independent checks](check.py) reconstruct the original owner IDs, allocation attempts and release counts. They compare ordered priorities with a sorted copy, check both nth partitions, and compare lower, upper and first-equal positions with bisection. Invalid indices and denied construction or query allocations exercise the cleanup paths. Start in `core/` with the [Core tools](../README.md) built and GCC with its ASan/UBSan runtimes installed.

```sh
CC=gcc python3 bench/priority-algorithms/check.py --sanitize
```

The 6,812 histories and 52 selected Reference outcomes passed separately with Clang and GCC under ASan/UBSan. The existing order-statistics suite also passed 19,734 ordering and 5,480 heap histories with its original-pointer checks. The existing vector-search suite passed 5,986 histories and 28 Reference cases. These tests exercise specific library algorithms and native translations. The checker independently requires explicit settlement of every live resource on both exits.

[Matched search timings and custody receipts](https://github.com/vive-code-lang/vive/blob/9fce11ce46/core/bench/priority-algorithms/results/RESULTS.md)
