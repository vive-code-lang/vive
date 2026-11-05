# Deque rotation performance

At 65,536 words, the wrapped full-ring workloads took 0.871× and 0.873× Rust’s time for left and right rotation. With spare capacity they took 0.951× and 0.964× Rust’s time. Against the previous Vive composition using pop and push, the four ratios were 0.868, 0.871, 0.949 and 0.962. Full rings change only their head for the new operation. Partial rings move exactly a quarter of the elements in these inputs. These timings include construction, rotation, ordered drain and disposal.

At the same size, independently allocated two-word owners took 0.972–1.001× Rust’s time. Only full right rotation had its whole interquartile range below one (0.959–0.988). Each arm released all original payloads. The individual pop/push and growth comparison has its own results. [Individual operations](../deque-gap/shorter-ring/README.md) · [New rotation workload and controls](README.md)

The public client revision is `36494b0`, using the checked library from `16895dd`. The composed arm uses `ee5b2b1`. All 1,536 timing rows and 64 allocator-audit rows match original child stdout and stderr. The 2,017 measured-driver child processes exited successfully. The separate archive/build record includes the archive selector, compiler working directory, commands, output and exit statuses. The timings cover all 24 method orders in each of 16 cells. [Timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-rotate/results/timings.tsv) · [Allocation audits](results/allocations.tsv) · [Environment](results/environment.json) · [Child records](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-rotate/results/dispatch.jsonl.gz) · [Build records](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-rotate/results/build.jsonl.gz)

| Element | Count | Rotation | Vive µs per lifecycle | Vive/composed [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---|---:|---|---:|---|---|---|
| owners | 4,096 | Full left | 120.9 | 0.972 [0.961, 0.994] | 0.965 [0.951, 0.979] | 0.884 [0.873, 0.905] |
| owners | 4,096 | Full right | 119.3 | 0.973 [0.967, 0.979] | 0.964 [0.959, 0.970] | 0.780 [0.770, 0.794] |
| owners | 4,096 | Spare left | 137.1 | 0.986 [0.980, 1.008] | 1.094 [1.085, 1.107] | 0.990 [0.976, 1.007] |
| owners | 4,096 | Spare right | 135.6 | 0.967 [0.949, 0.975] | 1.079 [1.051, 1.090] | 0.892 [0.874, 0.904] |
| owners | 65,536 | Full left | 2174.9 | 0.974 [0.947, 1.007] | 0.987 [0.972, 1.002] | 0.916 [0.888, 0.937] |
| owners | 65,536 | Full right | 2015.7 | 0.970 [0.945, 0.995] | 0.972 [0.959, 0.988] | 0.874 [0.864, 0.884] |
| owners | 65,536 | Spare left | 2163.3 | 0.970 [0.958, 0.993] | 1.001 [0.974, 1.023] | 0.911 [0.899, 0.940] |
| owners | 65,536 | Spare right | 2158.4 | 0.955 [0.946, 0.979] | 0.994 [0.972, 1.012] | 0.924 [0.909, 0.953] |
| words | 4,096 | Full left | 13.7 | 0.860 [0.839, 0.885] | 0.782 [0.748, 0.806] | 0.802 [0.786, 0.817] |
| words | 4,096 | Full right | 14.0 | 0.871 [0.844, 0.907] | 0.811 [0.769, 0.872] | 0.823 [0.787, 0.842] |
| words | 4,096 | Spare left | 15.9 | 0.951 [0.897, 0.965] | 0.906 [0.863, 0.913] | 0.933 [0.918, 0.958] |
| words | 4,096 | Spare right | 15.9 | 0.949 [0.918, 0.966] | 0.862 [0.819, 0.913] | 0.915 [0.887, 0.929] |
| words | 65,536 | Full left | 231.6 | 0.868 [0.849, 0.885] | 0.871 [0.836, 0.900] | 0.776 [0.747, 0.793] |
| words | 65,536 | Full right | 231.9 | 0.871 [0.861, 0.892] | 0.873 [0.856, 0.916] | 0.776 [0.767, 0.795] |
| words | 65,536 | Spare left | 279.6 | 0.949 [0.935, 0.969] | 0.951 [0.929, 0.988] | 0.935 [0.923, 0.949] |
| words | 65,536 | Spare right | 279.4 | 0.962 [0.942, 0.984] | 0.964 [0.927, 0.979] | 0.939 [0.920, 0.951] |
