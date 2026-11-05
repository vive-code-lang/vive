# Adjacent deduplication performance

## Owning compaction cursor

At `7a69446`, the 65,536-word workload with runs of eight took 0.693× the previous implementation’s time and 1.310× Rust’s time. For owning keys, distinct, alternating and eight-element runs took 0.979–0.984× the previous time. One all-equal run took 1.041× the previous time and 0.924× Rust’s. The cursor retains the original first element of each run and releases each duplicate as it is read. [Implementation and workloads](README.md)

The comparison ran both Vive revisions, Rust and C++ once in each of the 24 possible method orders for each input and size. Each sample includes four full lifecycles. All 1,536 timing rows match the Python digest. The 48 separate allocation audits confirm a single backing allocation for each vector and one two-word allocation for each owning key. Brackets show inclusive interquartile ranges of the paired ratios. [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/vector-dedup/results/compaction/timings.tsv) · [Allocation audits](results/compaction/allocations.tsv) · [Environment and revisions](results/compaction/environment.json)

| Keys | Entries | Input | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|---|
| Words | 4,096 | Distinct | 1.000 [0.983–1.016] | 1.097 [1.053–1.126] | 0.848 [0.838–0.859] |
| Words | 4,096 | Runs of eight | 0.668 [0.657–0.683] | 1.370 [1.282–1.403] | 0.913 [0.868–0.926] |
| Words | 4,096 | All equal | 1.006 [0.981–1.035] | 1.292 [1.205–1.410] | 1.119 [1.087–1.166] |
| Words | 4,096 | Alternating | 1.005 [0.991–1.044] | 1.145 [1.123–1.172] | 0.863 [0.838–0.886] |
| Words | 65,536 | Distinct | 1.000 [0.983–1.029] | 1.136 [1.113–1.171] | 0.806 [0.788–0.825] |
| Words | 65,536 | Runs of eight | 0.693 [0.683–0.718] | 1.310 [1.289–1.355] | 0.833 [0.829–0.863] |
| Words | 65,536 | All equal | 0.998 [0.977–1.008] | 1.208 [1.187–1.220] | 1.063 [1.047–1.080] |
| Words | 65,536 | Alternating | 0.970 [0.956–1.003] | 1.130 [1.123–1.135] | 0.794 [0.785–0.797] |
| Owners | 4,096 | Distinct | 0.992 [0.976–1.012] | 0.910 [0.899–0.940] | 0.843 [0.833–0.867] |
| Owners | 4,096 | Runs of eight | 0.833 [0.824–0.846] | 0.881 [0.828–0.922] | 0.830 [0.806–0.841] |
| Owners | 4,096 | All equal | 0.879 [0.860–0.891] | 0.887 [0.875–0.899] | 0.814 [0.807–0.824] |
| Owners | 4,096 | Alternating | 0.984 [0.966–0.989] | 0.906 [0.895–0.914] | 0.827 [0.815–0.839] |
| Owners | 65,536 | Distinct | 0.979 [0.957–0.995] | 0.909 [0.899–0.917] | 0.848 [0.838–0.859] |
| Owners | 65,536 | Runs of eight | 0.981 [0.963–1.000] | 0.913 [0.891–0.932] | 0.832 [0.823–0.848] |
| Owners | 65,536 | All equal | 1.041 [1.029–1.073] | 0.924 [0.912–0.949] | 0.838 [0.824–0.853] |
| Owners | 65,536 | Alternating | 0.984 [0.960–0.997] | 0.915 [0.898–0.931] | 0.838 [0.816–0.850] |

## Initial implementation

At `18d32f5`, compacting 65,536 two-word owning keys took 0.87–0.94× Rust’s time across the four inputs. Words took 1.13× Rust on distinct or alternating keys, 1.22× on one equal run, and 1.89× on runs of eight. The full lifecycle includes construction, compaction, consuming every survivor and freeing all allocations. [Workloads](README.md) · [Raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/vector-dedup/results/timings.tsv)

Each cell contains 24 paired blocks with four complete runs per sample. All 384 blocks matched the expected digest and each method order occurred four times per cell. The 48 allocation audits recorded one backing allocation plus one 16-byte allocation per owning key. Brackets show inclusive interquartile ranges for the within-block ratios. [Environment](results/environment.json) · [Allocation audits](results/allocations.tsv)

| Keys | Entries | Input | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|
| Words | 4,096 | Distinct | 1.131 [1.102–1.142] | 0.850 [0.837–0.871] |
| Words | 4,096 | Runs of eight | 2.001 [1.850–2.073] | 1.357 [1.292–1.368] |
| Words | 4,096 | All equal | 1.388 [1.270–1.479] | 1.131 [1.101–1.179] |
| Words | 4,096 | Alternating | 1.127 [1.079–1.137] | 0.847 [0.834–0.858] |
| Words | 65,536 | Distinct | 1.128 [1.099–1.140] | 0.794 [0.772–0.799] |
| Words | 65,536 | Runs of eight | 1.890 [1.857–1.944] | 1.217 [1.197–1.247] |
| Words | 65,536 | All equal | 1.218 [1.206–1.245] | 1.062 [1.033–1.077] |
| Words | 65,536 | Alternating | 1.135 [1.123–1.177] | 0.807 [0.794–0.828] |
| Owners | 4,096 | Distinct | 0.913 [0.899–0.923] | 0.844 [0.832–0.858] |
| Owners | 4,096 | Runs of eight | 1.073 [0.985–1.091] | 0.980 [0.969–0.993] |
| Owners | 4,096 | All equal | 1.013 [0.986–1.021] | 0.914 [0.905–0.930] |
| Owners | 4,096 | Alternating | 0.931 [0.916–0.952] | 0.847 [0.827–0.865] |
| Owners | 65,536 | Distinct | 0.941 [0.912–0.960] | 0.865 [0.841–0.889] |
| Owners | 65,536 | Runs of eight | 0.906 [0.859–0.939] | 0.854 [0.835–0.876] |
| Owners | 65,536 | All equal | 0.870 [0.849–0.892] | 0.804 [0.770–0.820] |
| Owners | 65,536 | Alternating | 0.931 [0.923–0.948] | 0.846 [0.832–0.862] |
