# Borrowed vector search performance

For owning keys at 65,536 elements, full-vector search took 0.978× Rust’s time in ascending query order and 1.070× in permuted order. A 65-key window took 0.897× and 0.929× respectively. Word search across these four cells took 1.043–1.215× Rust’s time. Each lifecycle builds the data and query vectors, executes one search per input element, and destroys both vectors. [Controls and workloads](README.md)

All 1,152 timing observations matched the Python bisection digest. The 48 allocation audits reconciled two vector backings, no resizes and exactly two 16-byte allocations per input element for owning keys. Brackets show inclusive interquartile ranges of 24 paired block ratios, with four complete lifecycles per sample. [Raw timings](results/timings.tsv) · [Allocation audits](results/allocations.tsv) · [Environment](results/environment.json)

| Keys | Entries | Range | Probe order | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|---|
| Words | 4,096 | Whole | Ascending | 1.045 [1.032–1.056] | 0.932 [0.916–0.957] |
| Words | 4,096 | Whole | Permuted | 1.037 [1.019–1.054] | 0.927 [0.921–0.944] |
| Words | 4,096 | Up to 65 | Ascending | 1.053 [1.036–1.085] | 1.011 [0.987–1.052] |
| Words | 4,096 | Up to 65 | Permuted | 1.043 [1.016–1.053] | 0.958 [0.932–0.970] |
| Words | 65,536 | Whole | Ascending | 1.066 [1.008–1.103] | 0.954 [0.900–0.997] |
| Words | 65,536 | Whole | Permuted | 1.215 [1.151–1.247] | 0.991 [0.947–1.035] |
| Words | 65,536 | Up to 65 | Ascending | 1.043 [1.020–1.072] | 1.034 [1.014–1.056] |
| Words | 65,536 | Up to 65 | Permuted | 1.114 [1.066–1.137] | 1.011 [0.991–1.038] |
| Owners | 4,096 | Whole | Ascending | 0.950 [0.936–0.983] | 0.840 [0.818–0.860] |
| Owners | 4,096 | Whole | Permuted | 0.972 [0.946–0.990] | 0.736 [0.718–0.748] |
| Owners | 4,096 | Up to 65 | Ascending | 0.921 [0.907–0.941] | 1.051 [1.023–1.078] |
| Owners | 4,096 | Up to 65 | Permuted | 0.922 [0.903–0.953] | 1.174 [1.143–1.195] |
| Owners | 65,536 | Whole | Ascending | 0.978 [0.954–0.994] | 1.044 [1.010–1.063] |
| Owners | 65,536 | Whole | Permuted | 1.070 [1.057–1.108] | 0.989 [0.976–1.004] |
| Owners | 65,536 | Up to 65 | Ascending | 0.897 [0.877–0.916] | 1.020 [0.975–1.054] |
| Owners | 65,536 | Up to 65 | Permuted | 0.929 [0.907–0.951] | 1.720 [1.661–1.754] |
