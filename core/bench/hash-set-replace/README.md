# HashSet replacement

`set_replace` inserts a key and returns through its success exit if the key was absent. On an equal-key hit it installs the incoming owner in the original dense slot. The other exit returns a `HashSetReturned`; `set_replace_result` yields the displaced owner on success or the uninserted candidate on refusal. Both outcomes preserve the set. The existing insertion path handles misses and capacity growth. [Library](../../std/owned_hash_set.vive)

Both GCC 13 and Clang 18 sanitizer runs checked 1,131 stock Rust cases and 1,211 native allocation histories against a slot model, including 97 Reference executions each. Native hooks identified 8,480 original payload allocations and 19,815 table-slot transitions per host. An independently allocated but equal key returned the original allocation rather than a clone. Six refused growth attempts returned the caller's candidate with the table unchanged. A Lean proof follows the actual Reference take and put through the occupied slot; it preserves every other read and allocator memory. [Checked client](probe.vive) · [Rust oracle](stock.rs) · [Lean proof](Replace.lean)

## Rust 1.88 timings

The selected source was `0fe19fffb882899b5b1b0bad9bc36abcadc31f9d`. A second checked implementation, `ba80247b3f837f4f6e98c12ee080be010d517170`, reused the search result on a miss by extracting a shared insertion helper. Rust used its standard `HashSet` and default hasher. Shapes include construction, key creation, replacement, a final length read and destruction. Words occupy eight bytes and resident owning descriptors occupy 16 bytes in both implementations. The suite uses 4,096 and 65,536 keys and two link orders.

Of 411 attempted three-arm groups, 336 met the declared CPU-time and sibling-isolation thresholds. The helper version took materially longer than the selected version in 26 of 28 size/payload/workload comparisons. The table shows median selected Vive time divided by Rust time at 65,536 elements, with the clock linked first and then the workload linked first.

| Lifecycle | Words | Two-word owners |
| --- | ---: | ---: |
| Build only | 0.956 / 0.962 | 0.680 / 0.683 |
| Sequential existing keys | 0.802 / 0.812 | 0.579 / 0.581 |
| Permuted existing keys | 0.810 / 0.807 | 0.617 / 0.627 |
| New keys, space reserved | 1.250 / 1.250 | 0.705 / 0.696 |
| Alternating existing and new | 0.985 / 0.987 | 0.689 / 0.695 |
| One repeated existing key | 0.685 / 0.687 | 0.602 / 0.608 |
| New keys requiring growth | 0.863 / 0.870 | 0.757 / 0.756 |

In this first implementation, reserved word misses took longer than Rust. In the growth workload Vive's table and Rust's table use different capacity policies. These times cover the entire collection lifecycle. [Paired timings and quartiles](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/hash-set-replace/results/paired-variants.tsv) · [Allocations and digests](results/allocations.tsv)

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation). Run `python3 bench/hash-set-replace/check.py --sanitize` for conformance and `python3 bench/hash-set-replace/measure.py --out /tmp/hash-replace` for the model and allocation controls.


## Inserting a missing replacement into spare storage

On a miss the lookup has already found the zero link at the end of the bucket chain. When the dense table has spare capacity and no holes, `set_replace` links the candidate at its next slot directly. When the table has a hole or must grow, the ordinary insertion path still handles reuse and allocation refusal. A proof covers transferring the candidate to the vacant slot and shows the predecessor cannot be the new link's own terminator. [Checked slot transfer](Replace.lean)

A second three-arm study measured this version (`831d2bcf`), its baseline (`b502f684`) and Rust 1.88 using the same workload. At 65,536 keys, the reserved word-miss lifecycle took 0.804 / 0.788 times the baseline and 1.003 / 0.990 times Rust. The owning-key version took 0.933 / 0.937 times the baseline and 0.650 / 0.655 times Rust. Each pair lists the clock-first and kernel-first link orders.

Across both sizes, payloads and all seven workloads, eight of the 28 comparisons met the threshold for a gain and none met the threshold for a loss. The threshold requires at least a 5% median difference and an interquartile range entirely on the same side of equality in each link order. The results include smaller regressions. For example, at 65,536 permuted existing word keys, the median slowdown was 4.9% / 4.8%. A separate ordinary insertion client produced identical emitted C, object code and both linked executables across the variants. Its 32 digest controls also agreed. [All paired results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/hash-set-replace/results/spare-paired-rust.tsv) · [Allocations](results/spare-allocations.tsv) · [Source pins](results/spare-sources.json)
