# Sorting and median selection

At `79f61bb`, the forward partition reduced sorting time on 65,536 mixed words by 64% against the previous Vive release. It took 1.71× Rust's time and 0.48× C++'s time. Selecting the median on the same input took 1.29× Rust's time and 41% less time than the previous Vive binary. Mixed owning-key sort and selection took 1.34× and 1.11× Rust's time. Selection on 65,536 owning keys with 32 distinct ranks regressed 5.6% against the previous Vive release. [Checked implementation](../../std/order_statistics.vive) · [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/order-statistics/results/forward/timings.tsv)

Every cell uses 24 paired blocks with the previous `906ab2c` binary, Rust and C++. All 24 arm orders appear once per cell. Samples cover four complete lifecycles, and all 768 blocks matched the expected result. The 96 fresh allocation audits recorded the expected backing store and every two-word owning payload. [Environment](results/forward/environment.json) · [Allocation audits](results/forward/allocations.tsv)

### Word sort

| Entries | Input | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|
| 4,096 | Mixed | 0.388 [0.378–0.393] | 1.738 [1.693–1.792] | 0.511 [0.498–0.529] |
| 4,096 | 32 ranks | 0.634 [0.617–0.656] | 2.036 [1.937–2.124] | 0.648 [0.608–0.659] |
| 4,096 | Ascending | 1.010 [0.997–1.017] | 0.931 [0.919–0.949] | 0.351 [0.349–0.360] |
| 4,096 | Descending | 1.005 [0.995–1.012] | 1.021 [0.990–1.047] | 0.481 [0.471–0.487] |
| 65,536 | Mixed | 0.357 [0.345–0.372] | 1.708 [1.663–1.775] | 0.484 [0.470–0.515] |
| 65,536 | 32 ranks | 0.694 [0.678–0.707] | 2.204 [2.152–2.253] | 0.589 [0.581–0.597] |
| 65,536 | Ascending | 0.993 [0.947–1.025] | 0.994 [0.959–1.016] | 0.284 [0.280–0.288] |
| 65,536 | Descending | 0.992 [0.975–1.010] | 1.059 [1.050–1.075] | 0.400 [0.385–0.406] |

### Word median

| Entries | Input | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|
| 4,096 | Mixed | 0.454 [0.432–0.486] | 1.172 [1.117–1.244] | 0.835 [0.792–0.895] |
| 4,096 | 32 ranks | 0.743 [0.707–0.768] | 0.883 [0.838–0.901] | 0.645 [0.622–0.672] |
| 4,096 | Ascending | 0.941 [0.926–0.968] | 0.630 [0.602–0.651] | 0.843 [0.830–0.866] |
| 4,096 | Descending | 0.717 [0.700–0.735] | 0.718 [0.697–0.751] | 0.941 [0.921–0.961] |
| 65,536 | Mixed | 0.591 [0.566–0.606] | 1.290 [1.274–1.370] | 0.620 [0.600–0.636] |
| 65,536 | 32 ranks | 0.922 [0.909–0.960] | 1.591 [1.553–1.627] | 0.793 [0.772–0.813] |
| 65,536 | Ascending | 0.952 [0.925–0.961] | 0.753 [0.725–0.776] | 0.814 [0.785–0.834] |
| 65,536 | Descending | 0.751 [0.731–0.780] | 0.815 [0.798–0.860] | 0.862 [0.829–0.907] |

### Owning-key sort

| Entries | Input | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|
| 4,096 | Mixed | 0.646 [0.631–0.663] | 1.383 [1.353–1.429] | 0.806 [0.770–0.819] |
| 4,096 | 32 ranks | 0.938 [0.914–0.960] | 1.090 [1.070–1.107] | 0.616 [0.599–0.621] |
| 4,096 | Ascending | 0.999 [0.976–1.015] | 1.007 [0.997–1.021] | 0.657 [0.642–0.672] |
| 4,096 | Descending | 0.989 [0.967–0.997] | 0.996 [0.963–1.018] | 0.685 [0.668–0.705] |
| 65,536 | Mixed | 0.628 [0.607–0.658] | 1.340 [1.273–1.373] | 0.786 [0.759–0.826] |
| 65,536 | 32 ranks | 0.913 [0.881–0.926] | 1.010 [0.962–1.040] | 0.605 [0.591–0.627] |
| 65,536 | Ascending | 1.005 [0.963–1.070] | 1.008 [0.982–1.074] | 0.604 [0.587–0.640] |
| 65,536 | Descending | 0.999 [0.950–1.062] | 1.023 [0.982–1.068] | 0.686 [0.674–0.704] |

### Owning-key median

| Entries | Input | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|
| 4,096 | Mixed | 0.816 [0.805–0.827] | 1.068 [1.038–1.086] | 0.890 [0.878–0.910] |
| 4,096 | 32 ranks | 0.944 [0.910–0.971] | 1.041 [1.012–1.054] | 0.813 [0.798–0.831] |
| 4,096 | Ascending | 0.972 [0.959–1.003] | 0.929 [0.896–0.942] | 0.883 [0.846–0.907] |
| 4,096 | Descending | 1.010 [0.994–1.027] | 0.949 [0.939–0.953] | 0.995 [0.980–1.010] |
| 65,536 | Mixed | 0.946 [0.904–0.980] | 1.113 [1.079–1.132] | 0.935 [0.884–0.961] |
| 65,536 | 32 ranks | 1.056 [1.020–1.075] | 1.231 [1.200–1.254] | 0.925 [0.913–0.948] |
| 65,536 | Ascending | 1.007 [0.971–1.050] | 0.945 [0.916–1.011] | 0.909 [0.873–0.940] |
| 65,536 | Descending | 0.993 [0.958–1.021] | 0.888 [0.871–0.908] | 0.915 [0.892–0.934] |

## Monotone runs and selection budget

At `906ab2c`, scanning for a monotone input reduced sorting time on 65,536 ascending or descending words by 94–96% against the previous binary. Vive took 0.99× Rust's time on ascending words and 1.07× on descending words. Sorting mixed words still took 4.60× Rust's time. Raising the sampled-selection budget reduced the time for a mixed-word median by 69% and for a 32-rank word median by 72% at the same size. They took 2.25× and 1.76× Rust's time, respectively. On mixed owning keys the median took 1.17× Rust's time. [Workloads and controls](README.md) · [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/order-statistics/results/adaptive/timings.tsv)

Each of the 24 paired blocks includes both Vive executables with Rust and C++. All 24 method orders occur once per cell. Each sample runs four whole lifecycles. Brackets give the inclusive interquartile range of the within-block ratios. The 96 fresh allocation audits matched the expected result and counted the same owning payloads. [Environment](results/adaptive/environment.json) · [Allocation audits](results/adaptive/allocations.tsv)

### Word sort

| Entries | Input | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|
| 4,096 | Mixed | 1.035 [1.007–1.058] | 4.504 [4.450–4.585] | 1.308 [1.278–1.354] |
| 4,096 | 32 ranks | 1.131 [1.094–1.147] | 3.121 [3.029–3.170] | 0.976 [0.936–1.020] |
| 4,096 | Ascending | 0.070 [0.069–0.072] | 0.913 [0.869–0.947] | 0.349 [0.345–0.354] |
| 4,096 | Descending | 0.093 [0.093–0.094] | 1.005 [0.977–1.041] | 0.476 [0.469–0.482] |
| 65,536 | Mixed | 1.008 [0.985–1.043] | 4.604 [4.480–4.846] | 1.357 [1.312–1.391] |
| 65,536 | 32 ranks | 1.015 [0.973–1.050] | 3.152 [3.030–3.277] | 0.841 [0.819–0.871] |
| 65,536 | Ascending | 0.045 [0.045–0.047] | 0.991 [0.976–1.039] | 0.286 [0.282–0.292] |
| 65,536 | Descending | 0.056 [0.053–0.057] | 1.071 [1.036–1.081] | 0.400 [0.387–0.407] |

### Word median

| Entries | Input | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|
| 4,096 | Mixed | 0.589 [0.555–0.620] | 2.564 [2.467–2.685] | 1.804 [1.781–1.923] |
| 4,096 | 32 ranks | 0.995 [0.958–1.031] | 1.210 [1.170–1.227] | 0.877 [0.846–0.926] |
| 4,096 | Ascending | 0.988 [0.964–1.003] | 0.692 [0.672–0.719] | 0.890 [0.860–0.911] |
| 4,096 | Descending | 0.997 [0.977–1.015] | 0.992 [0.957–1.011] | 1.287 [1.252–1.335] |
| 65,536 | Mixed | 0.310 [0.307–0.318] | 2.248 [2.210–2.286] | 1.056 [1.036–1.084] |
| 65,536 | 32 ranks | 0.282 [0.275–0.292] | 1.758 [1.708–1.801] | 0.866 [0.836–0.894] |
| 65,536 | Ascending | 0.999 [0.946–1.026] | 0.773 [0.748–0.796] | 0.859 [0.815–0.887] |
| 65,536 | Descending | 0.985 [0.961–1.008] | 1.081 [1.046–1.119] | 1.194 [1.154–1.224] |

### Owning-key sort

| Entries | Input | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|
| 4,096 | Mixed | 1.019 [1.002–1.056] | 2.184 [2.159–2.222] | 1.249 [1.215–1.275] |
| 4,096 | 32 ranks | 1.025 [1.003–1.045] | 1.174 [1.134–1.197] | 0.667 [0.655–0.688] |
| 4,096 | Ascending | 0.236 [0.231–0.243] | 1.016 [1.000–1.038] | 0.662 [0.656–0.672] |
| 4,096 | Descending | 0.290 [0.282–0.300] | 1.028 [0.999–1.065] | 0.698 [0.691–0.734] |
| 65,536 | Mixed | 1.011 [0.984–1.048] | 2.168 [2.095–2.239] | 1.265 [1.232–1.319] |
| 65,536 | 32 ranks | 1.004 [0.986–1.040] | 1.104 [1.087–1.138] | 0.681 [0.649–0.702] |
| 65,536 | Ascending | 0.148 [0.144–0.154] | 0.990 [0.939–1.028] | 0.583 [0.557–0.612] |
| 65,536 | Descending | 0.179 [0.172–0.184] | 1.010 [0.965–1.020] | 0.681 [0.656–0.697] |

### Owning-key median

| Entries | Input | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|
| 4,096 | Mixed | 0.788 [0.767–0.800] | 1.307 [1.286–1.344] | 1.097 [1.076–1.118] |
| 4,096 | 32 ranks | 1.000 [0.983–1.014] | 1.088 [1.060–1.099] | 0.849 [0.834–0.861] |
| 4,096 | Ascending | 1.008 [0.994–1.034] | 0.943 [0.926–0.956] | 0.895 [0.875–0.910] |
| 4,096 | Descending | 1.003 [0.985–1.044] | 0.944 [0.930–0.990] | 0.983 [0.970–1.013] |
| 65,536 | Mixed | 0.581 [0.573–0.592] | 1.165 [1.144–1.200] | 0.977 [0.961–1.009] |
| 65,536 | 32 ranks | 0.565 [0.534–0.586] | 1.155 [1.127–1.195] | 0.897 [0.876–0.910] |
| 65,536 | Ascending | 1.011 [0.988–1.054] | 0.961 [0.926–0.984] | 0.885 [0.871–0.918] |
| 65,536 | Descending | 0.993 [0.974–1.047] | 0.887 [0.847–0.919] | 0.918 [0.888–0.952] |

## Initial release

At `98b1a4e`, sorting 65,536 mixed words took 4.59× Rust's time. Sorting ascending words took 22.09× because the initial algorithm kept partitioning an already sorted range. Selecting the median of mixed words took 7.20× Rust's time. For owning keys the corresponding mixed-input ratios were 2.16× for sorting and 1.94× for selection. Generating the input, allocating the owners, observing the result and releasing it are included. [Workloads and controls](README.md) · [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/order-statistics/results/timings.tsv)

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
