# Sorting and median selection

At `98b1a4e`, sorting 65,536 mixed words took 4.59× Rust's time. Sorting ascending words took 22.09× because the initial algorithm kept partitioning an already sorted range. Selecting the median of mixed words took 7.20× Rust's time. For owning keys the corresponding mixed-input ratios were 2.16× for sorting and 1.94× for selection. Generating the input, allocating the owners, observing the result and releasing it are included. [Workloads and controls](README.md) · [Raw timings](results/timings.tsv)

Each cell contains 24 paired blocks on one Xeon 8573C core. All six orders occur four times per cell. Each sample runs four complete lifecycles. The tables report the median ratio within blocks and its inclusive interquartile range. All 768 blocks matched the independent expected digest. The 96 separate allocation audits recorded one allocation and release per word-vector lifecycle and one additional 16-byte pair per owning key. [Environment](results/environment.json) · [Allocation audits](results/allocations.tsv)

### Word sort

| Entries | Input | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|
| 4,096 | Mixed | 4.326 [4.263–4.449] | 1.292 [1.233–1.336] |
| 4,096 | 32 ranks | 2.745 [2.591–2.849] | 0.883 [0.852–0.929] |
| 4,096 | Ascending | 12.575 [11.939–12.976] | 5.004 [4.965–5.061] |
| 4,096 | Descending | 10.784 [10.355–11.143] | 5.096 [4.886–5.193] |
| 65,536 | Mixed | 4.589 [4.366–4.710] | 1.335 [1.302–1.367] |
| 65,536 | 32 ranks | 3.108 [2.998–3.186] | 0.835 [0.816–0.849] |
| 65,536 | Ascending | 22.086 [21.397–22.546] | 6.266 [5.939–6.470] |
| 65,536 | Descending | 19.224 [18.748–19.619] | 7.245 [7.080–7.442] |

### Word median

| Entries | Input | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|
| 4,096 | Mixed | 4.449 [4.194–4.546] | 3.229 [3.180–3.326] |
| 4,096 | 32 ranks | 1.169 [1.137–1.208] | 0.864 [0.845–0.897] |
| 4,096 | Ascending | 0.685 [0.647–0.709] | 0.902 [0.870–0.923] |
| 4,096 | Descending | 0.993 [0.912–1.014] | 1.293 [1.261–1.318] |
| 65,536 | Mixed | 7.199 [6.962–7.293] | 3.394 [3.279–3.516] |
| 65,536 | 32 ranks | 6.247 [5.984–6.344] | 3.098 [2.970–3.150] |
| 65,536 | Ascending | 0.788 [0.772–0.824] | 0.860 [0.839–0.885] |
| 65,536 | Descending | 1.078 [1.045–1.090] | 1.192 [1.153–1.217] |

### Owning-key sort

| Entries | Input | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|
| 4,096 | Mixed | 2.135 [2.084–2.174] | 1.243 [1.226–1.261] |
| 4,096 | 32 ranks | 1.150 [1.119–1.174] | 0.646 [0.627–0.663] |
| 4,096 | Ascending | 4.244 [4.166–4.322] | 2.753 [2.679–2.850] |
| 4,096 | Descending | 3.533 [3.475–3.621] | 2.435 [2.340–2.522] |
| 65,536 | Mixed | 2.159 [2.105–2.202] | 1.243 [1.205–1.276] |
| 65,536 | 32 ranks | 1.097 [1.060–1.134] | 0.668 [0.653–0.689] |
| 65,536 | Ascending | 6.642 [6.413–6.898] | 3.941 [3.813–4.075] |
| 65,536 | Descending | 5.384 [5.280–5.648] | 3.743 [3.490–3.857] |

### Owning-key median

| Entries | Input | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|
| 4,096 | Mixed | 1.651 [1.617–1.699] | 1.385 [1.356–1.404] |
| 4,096 | 32 ranks | 1.079 [1.068–1.093] | 0.845 [0.828–0.860] |
| 4,096 | Ascending | 0.931 [0.911–0.947] | 0.901 [0.884–0.915] |
| 4,096 | Descending | 0.935 [0.928–0.955] | 1.000 [0.984–1.009] |
| 65,536 | Mixed | 1.944 [1.896–2.001] | 1.660 [1.625–1.712] |
| 65,536 | 32 ranks | 2.038 [1.947–2.139] | 1.578 [1.526–1.666] |
| 65,536 | Ascending | 0.929 [0.909–0.960] | 0.898 [0.862–0.945] |
| 65,536 | Descending | 0.868 [0.845–0.911] | 0.880 [0.834–0.946] |
