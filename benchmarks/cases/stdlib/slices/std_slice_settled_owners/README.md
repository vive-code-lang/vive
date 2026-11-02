# Stable sorting with explicit projected-key settlement

Each projected key owns a two-word ticket. The operation settles every acquired key before applying the stable permutation. The timed prefix and suffix shapes include successful sorting, refusal while projecting a key, and refusal while settling an acquired key. The complete ordered digest detects a partial permutation.

[Original owning workload and settlement histories](../../../../../core/bench/slice-bound-sort/check_cached_owners.py)
