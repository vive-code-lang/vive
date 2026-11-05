# Borrowed vector search performance

## Typed slices

At `0119971`, the vector range methods open a typed slice and translate its relative search result back to an absolute index. On 65,536 owning keys this took 0.970–0.986× the previous time across the four cases. The largest improvement was for a full range with permuted queries. At the same size, words took 1.005–1.010× the previous time. The full permuted word cell had a median of 1.010× with an interquartile range of 1.002–1.030×. [Slice implementation and custody tests](../slices/README.md)

All 1,536 timed samples matched the same Python bisection digest. Each cell ran all 24 method orders for the current Vive, previous Vive, Rust and C++ executables. The 48 separate allocation audits cover current Vive, Rust and C++. Every one retained both vector backings and all expected individual key allocations. [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/vector-search/results/slices/timings.tsv) · [Allocation audits](results/slices/allocations.tsv) · [Environment and source revisions](results/slices/environment.json)

| Keys | Entries | Range | Probe order | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|---|---|
| Words | 4,096 | Whole | Ascending | 0.993 [0.987–1.004] | 1.039 [1.025–1.052] | 0.918 [0.905–0.934] |
| Words | 4,096 | Whole | Permuted | 0.988 [0.978–0.995] | 1.027 [0.991–1.040] | 0.919 [0.906–0.923] |
| Words | 4,096 | Up to 65 | Ascending | 1.005 [0.999–1.027] | 1.066 [1.047–1.099] | 1.022 [1.004–1.042] |
| Words | 4,096 | Up to 65 | Permuted | 1.003 [0.992–1.012] | 1.041 [1.011–1.050] | 0.969 [0.958–0.986] |
| Words | 65,536 | Whole | Ascending | 1.010 [0.991–1.018] | 1.095 [1.086–1.115] | 0.965 [0.954–0.974] |
| Words | 65,536 | Whole | Permuted | 1.010 [1.002–1.030] | 1.232 [1.212–1.252] | 1.000 [0.990–1.024] |
| Words | 65,536 | Up to 65 | Ascending | 1.007 [0.989–1.018] | 1.040 [1.022–1.058] | 1.049 [1.027–1.061] |
| Words | 65,536 | Up to 65 | Permuted | 1.005 [0.995–1.018] | 1.115 [1.108–1.123] | 0.998 [0.986–1.016] |
| Owners | 4,096 | Whole | Ascending | 0.984 [0.965–0.996] | 0.928 [0.920–0.948] | 0.828 [0.812–0.843] |
| Owners | 4,096 | Whole | Permuted | 0.989 [0.975–1.007] | 0.974 [0.966–0.984] | 0.729 [0.716–0.739] |
| Owners | 4,096 | Up to 65 | Ascending | 0.983 [0.971–0.997] | 0.909 [0.894–0.926] | 1.043 [1.031–1.057] |
| Owners | 4,096 | Up to 65 | Permuted | 0.988 [0.977–0.996] | 0.907 [0.899–0.920] | 1.155 [1.137–1.165] |
| Owners | 65,536 | Whole | Ascending | 0.980 [0.959–1.009] | 0.958 [0.946–0.974] | 1.033 [1.013–1.054] |
| Owners | 65,536 | Whole | Permuted | 0.970 [0.958–0.997] | 1.049 [1.035–1.074] | 0.972 [0.946–0.990] |
| Owners | 65,536 | Up to 65 | Ascending | 0.985 [0.966–1.000] | 0.881 [0.866–0.903] | 0.975 [0.951–1.011] |
| Owners | 65,536 | Up to 65 | Permuted | 0.986 [0.976–1.000] | 0.919 [0.910–0.929] | 1.636 [1.604–1.671] |

## Initial range implementation

For owning keys at 65,536 elements, full-vector search took 0.978× Rust’s time in ascending query order and 1.070× in permuted order. A 65-key window took 0.897× and 0.929× respectively. Word search across these four cells took 1.043–1.215× Rust’s time. Each lifecycle builds the data and query vectors, executes one search per input element, and destroys both vectors. [Controls and workloads](README.md)

All 1,152 timing observations matched the Python bisection digest. The 48 allocation audits reconciled two vector backings, no resizes and exactly two 16-byte allocations per input element for owning keys. Brackets show inclusive interquartile ranges of 24 paired block ratios, with four complete lifecycles per sample. [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/vector-search/results/timings.tsv) · [Allocation audits](results/allocations.tsv) · [Environment](results/environment.json)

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
