# Borrowed B-tree lookup performance

At 65,536 entries, Vive took 1.053–1.101× Rust’s time on ascending inputs and 1.275–1.370× on permuted inputs. Each run includes construction, the transient query owners, reading resident data, and destruction. The map reads a whole pair on alternating queries. The set reads the stored key. [Workloads and controls](README.md)

The corrected Vive revision is `2270421`. The fourth arm uses `0cea575`, which terminates on these append-only workloads but could loop after node recycling. The corrected getter stops at the first-child leaf marker. At 65,536 entries its median time was 0.992–1.019× the earlier implementation. The permuted one-quarter-hit map was 1.011× with interquartile range 1.003–1.027. These comparisons include the compiler changes between the two revisions. [Recycled-node regression](../ordered/check.py)

All 1,536 timing samples matched the independent digest. The 48 untimed allocation runs verified balanced frees and the expected two-word owners in all three implementations. Each ratio is the median of 24 within-block ratios. Brackets give inclusive quartiles. [Timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/borrowed-tree/results/timings.tsv) · [Allocation audits](results/allocations.tsv) · [Environment](results/environment.json)

| Collection | Entries | Order | Hit fraction | Vive/Rust [IQR] | Vive/C++ [IQR] | Vive/prior [IQR] |
|---|---:|---|---:|---|---|---|
| Map | 4,096 | Ascending | 3/4 | 1.073 [1.054–1.083] | 1.064 [1.045–1.083] | 1.007 [0.986–1.019] |
| Map | 4,096 | Permuted | 3/4 | 1.417 [1.394–1.447] | 1.092 [1.076–1.101] | 0.991 [0.982–1.011] |
| Map | 4,096 | Ascending | 1/4 | 1.069 [1.058–1.082] | 1.063 [1.050–1.087] | 1.013 [0.997–1.025] |
| Map | 4,096 | Permuted | 1/4 | 1.400 [1.376–1.424] | 1.141 [1.137–1.159] | 1.000 [0.994–1.011] |
| Map | 65,536 | Ascending | 3/4 | 1.053 [1.028–1.087] | 0.836 [0.811–0.862] | 1.003 [0.978–1.023] |
| Map | 65,536 | Permuted | 3/4 | 1.275 [1.255–1.289] | 1.020 [0.989–1.024] | 1.000 [0.991–1.029] |
| Map | 65,536 | Ascending | 1/4 | 1.059 [1.037–1.085] | 0.816 [0.809–0.828] | 0.992 [0.966–1.019] |
| Map | 65,536 | Permuted | 1/4 | 1.307 [1.273–1.320] | 1.006 [0.988–1.022] | 1.011 [1.003–1.027] |
| Set | 4,096 | Ascending | 3/4 | 1.062 [1.049–1.072] | 1.078 [1.057–1.088] | 1.004 [0.997–1.013] |
| Set | 4,096 | Permuted | 3/4 | 1.506 [1.478–1.539] | 1.211 [1.204–1.222] | 1.011 [0.994–1.022] |
| Set | 4,096 | Ascending | 1/4 | 1.074 [1.057–1.096] | 1.105 [1.089–1.119] | 1.004 [0.990–1.015] |
| Set | 4,096 | Permuted | 1/4 | 1.511 [1.491–1.541] | 1.246 [1.229–1.266] | 1.017 [0.996–1.026] |
| Set | 65,536 | Ascending | 3/4 | 1.066 [1.041–1.081] | 0.797 [0.790–0.804] | 1.011 [0.988–1.029] |
| Set | 65,536 | Permuted | 3/4 | 1.338 [1.319–1.358] | 1.165 [1.138–1.181] | 0.998 [0.972–1.011] |
| Set | 65,536 | Ascending | 1/4 | 1.101 [1.083–1.133] | 0.824 [0.799–0.841] | 1.019 [1.000–1.067] |
| Set | 65,536 | Permuted | 1/4 | 1.370 [1.340–1.382] | 1.135 [1.108–1.151] | 0.999 [0.990–1.007] |
