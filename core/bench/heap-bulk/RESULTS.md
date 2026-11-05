# Bulk heap performance

At 65,536 keys, building the heap, popping the first 16 maxima and disposing the remainder took 0.975–1.064× Rust’s time on owning keys and 1.087–1.146× on words. Consuming the heap into a sorted vector and reading all its keys took 1.183–1.376× Rust’s time for owning keys and 0.946–1.086× for words. These are full lifecycle timings across the four input orders. [Workloads and controls](README.md)

All 2,304 samples matched the independently sorted digest. In 96 untimed allocation audits, every implementation obtained one vector backing, no resizes and exactly one two-word payload per owning key. Each cell reports 24 paired blocks with four full lifecycles per sample. Brackets are inclusive interquartile ranges. [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/heap-bulk/results/timings.tsv) · [Allocation audits](results/allocations.tsv) · [Environment](results/environment.json)

## Words

| Workload | Entries | Input | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|
| Build and pop 16 | 4,096 | Mixed | 1.029 [0.970–1.063] | 0.534 [0.526–0.568] |
| Build and pop 16 | 4,096 | Ascending | 0.994 [0.958–1.024] | 0.848 [0.814–0.883] |
| Build and pop 16 | 4,096 | Descending | 0.921 [0.887–0.952] | 0.463 [0.456–0.470] |
| Build and pop 16 | 4,096 | 32 ranks | 1.026 [0.979–1.065] | 0.605 [0.575–0.626] |
| Build and pop 16 | 65,536 | Mixed | 1.130 [1.114–1.149] | 0.531 [0.521–0.547] |
| Build and pop 16 | 65,536 | Ascending | 1.093 [1.068–1.117] | 0.897 [0.858–0.926] |
| Build and pop 16 | 65,536 | Descending | 1.087 [1.051–1.109] | 0.461 [0.452–0.472] |
| Build and pop 16 | 65,536 | 32 ranks | 1.146 [1.108–1.170] | 0.581 [0.562–0.598] |
| Build and sort | 4,096 | Mixed | 0.942 [0.869–1.011] | 0.419 [0.409–0.435] |
| Build and sort | 4,096 | Ascending | 0.811 [0.741–0.913] | 0.446 [0.423–0.471] |
| Build and sort | 4,096 | Descending | 0.813 [0.742–0.828] | 0.427 [0.405–0.439] |
| Build and sort | 4,096 | 32 ranks | 0.842 [0.803–0.886] | 0.397 [0.386–0.407] |
| Build and sort | 65,536 | Mixed | 0.946 [0.898–0.983] | 0.510 [0.489–0.529] |
| Build and sort | 65,536 | Ascending | 1.086 [1.046–1.127] | 0.680 [0.660–0.696] |
| Build and sort | 65,536 | Descending | 0.995 [0.953–1.030] | 0.609 [0.602–0.642] |
| Build and sort | 65,536 | 32 ranks | 0.989 [0.941–1.016] | 0.614 [0.596–0.636] |

## Owning keys

| Workload | Entries | Input | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---|---|
| Build and pop 16 | 4,096 | Mixed | 1.028 [1.015–1.053] | 0.948 [0.925–0.976] |
| Build and pop 16 | 4,096 | Ascending | 1.016 [0.988–1.033] | 1.028 [0.998–1.048] |
| Build and pop 16 | 4,096 | Descending | 0.973 [0.950–0.991] | 0.862 [0.851–0.892] |
| Build and pop 16 | 4,096 | 32 ranks | 1.018 [0.991–1.049] | 0.942 [0.929–0.968] |
| Build and pop 16 | 65,536 | Mixed | 0.997 [0.962–1.087] | 0.923 [0.899–0.990] |
| Build and pop 16 | 65,536 | Ascending | 1.017 [0.995–1.058] | 1.018 [0.984–1.061] |
| Build and pop 16 | 65,536 | Descending | 0.975 [0.946–1.014] | 0.786 [0.758–0.848] |
| Build and pop 16 | 65,536 | 32 ranks | 1.064 [1.031–1.109] | 1.018 [0.977–1.043] |
| Build and sort | 4,096 | Mixed | 1.311 [1.222–1.347] | 0.908 [0.889–0.936] |
| Build and sort | 4,096 | Ascending | 1.343 [1.314–1.366] | 1.123 [1.101–1.144] |
| Build and sort | 4,096 | Descending | 1.331 [1.308–1.367] | 0.988 [0.972–1.010] |
| Build and sort | 4,096 | 32 ranks | 1.190 [1.167–1.211] | 1.139 [1.086–1.174] |
| Build and sort | 65,536 | Mixed | 1.183 [1.168–1.226] | 1.128 [1.082–1.156] |
| Build and sort | 65,536 | Ascending | 1.376 [1.348–1.444] | 1.355 [1.321–1.427] |
| Build and sort | 65,536 | Descending | 1.331 [1.295–1.369] | 1.208 [1.179–1.226] |
| Build and sort | 65,536 | 32 ranks | 1.185 [1.171–1.237] | 1.402 [1.364–1.436] |
