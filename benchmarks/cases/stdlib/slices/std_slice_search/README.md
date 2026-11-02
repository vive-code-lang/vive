# First-equal search with ordered and permuted keys

Each call constructs 512 elements, runs the original search or sort, folds the results in the original order and releases storage. The expected outputs come from the historical runner’s independent Python model. This smaller power of two preserves the mixed search permutation and the stable-sort rank distribution.

[Original workload and evidence](../../../../../core/bench/algorithms/RESULTS.md)
