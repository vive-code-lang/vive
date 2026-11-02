# Stable sorting with separately owned projected keys

The selected prefix or suffix contains owning residents with repeated ranks. The projection creates one separately owned two-word ticket per resident. Sorting the cached ranks and original positions determines a stable permutation. The timed region includes projection, sorting and applying that permutation. The projection-refusal shape checks that the resident order is preserved and all acquired tickets can be released.

[Original owning workload and refusal histories](../../../../../core/bench/slice-bound-sort/check_cached_owners.py)
