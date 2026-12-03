# Skipping destruction of an empty sparse table

The C emitter reads the maintained live count before scanning an indexed table for disposable residents. When that count is zero it frees the backing directly. Nonempty tables retain their original reverse physical disposal order. A set of plain words already had an empty element disposer. The two word families produced identical native executables with and without the source change. [C emitter](../../Vive/Core/CLayout.lean) · [Exact physical comparison](results/physical-inputs.json)

The experiment measures complete reserve, fill, clear, optional refill and drop lifetimes. It uses the same hash-storage drivers for the original Vive issuer `df1c23a5`, the modified issuer `136e62e5` and Rust 1.88. Each arm calibrated its repeat count to 175 ms. Across 80 cells, 480 of 742 three-arm attempts were admitted. Every cell included all six execution orders with at least 98% process CPU time and zero busy ticks on the sibling. The original trial without an exclusive physical-core lock was discarded.

| Empty reserved table | Original, clock-first / kernel-first | Guarded, clock-first / kernel-first | Rust, clock-first / kernel-first |
| --- | ---: | ---: | ---: |
| Map of owners, 4,096 | 3.720 / 2.885 µs | 79 / 79 ns | 80 / 80 ns |
| Map of owners, 65,536 | 68.880 / 46.545 µs | 2.765 / 2.769 µs | 2.772 / 2.768 µs |
| Set of owners, 4,096 | 12.208 / 11.891 µs | 10.567 / 10.564 µs | 80 / 79 ns |
| Set of owners, 65,536 | 57.246 / 57.163 µs | 35.508 / 35.609 µs | 2.766 / 2.771 µs |

The four empty owning-table cases met the two-layout material-gain criterion. The other 36 workload/size combinations met neither the gain nor the loss criterion. The guarded 65K empty owning-set lifetime still took 12.82–12.83 times the stock Rust time. Elapsed measurements here include construction and destruction. [All 240 paired comparisons](results/strategies-ratios.tsv) · [Both-layout decisions](results/selection.json)

For the generated disposer, a Lean proof shows that skipping the scan preserves every release effect when the live count equals the number of occupied cells. Six local facts cover initialization, growth, successful put and take, and movement within or between tables in the Reference model. The native probes exercise sparse words, nested owners, denied allocations and an actual Rust host value. Neither proof establishes whole-native representation refinement. [Disposal proof](Empty.lean) · [Count facts](Count.lean) · [Original-owner probe](check.py) · [Opaque Rust host](host.rs)

## Check disposal or reconstruct the timing

For the current compiler, build the [Core tools](../README.md) and run `CC=gcc python3 bench/sparse-empty-drop/check.py --sanitize` from `core/` with ASan/UBSan installed. The runner compares the release trace against the original owner IDs, including moves between tables and allocator refusals.

To reconstruct the published quantiles, start in `core/` with the historical Git object available. The raw samples and groups are archived. Extract the original result directory into scratch and pass it to the [replay script](replay.py).

```sh
work=$(mktemp -d)
git archive 024f6d58d2060cc162b623c38ca296cfc50fe370 bench/sparse-empty-drop/results | tar -xf - -C "$work"
python3 bench/sparse-empty-drop/replay.py "$work/bench/sparse-empty-drop/results"
```

The script reconstructs 240 calibrations and the admission decisions from the saved child processes. It compares the reconstructed quantiles with the saved report. For other retrieval options see the [artifact guide](../../../docs/artifacts/README.md#restore-evidence). [Protocol](results/strategies-protocol.json) · [Grader record](results/qualification.json)
