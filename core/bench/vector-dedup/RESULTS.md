# Adjacent deduplication performance

At `18d32f5`, compacting 65,536 two-word owning keys took 0.87–0.94× Rust’s time across the four inputs. Words took 1.13× Rust on distinct or alternating keys, 1.22× on one equal run, and 1.89× on runs of eight. The full lifecycle includes construction, compaction, consuming every survivor and freeing all allocations. [Workloads](README.md) · [Raw samples](results/timings.tsv)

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
