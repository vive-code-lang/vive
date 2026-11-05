# Deque growth performance

At 65,536 elements, the repeated-growth owned-record workload took 0.917× the previous Vive time and 1.120× Rust’s time. The word workloads that grow once took 0.397–0.500× the previous time and 1.093–1.337× Rust’s time. These are complete lifecycles. The initial allocation, rotation, growth, drain and destruction are all timed. [Workloads and controls](README.md)

With separate two-word owners, the four large one-growth workloads measured 0.971–1.018× previous and 1.091–1.167× Rust. The one-quarter head case was 1.018 [0.994–1.030]× previous. At 4,096 owners both the one-quarter and one-half head cases were slower, with interquartile ranges above 1. Rust uses a reserved `VecDeque` and C++ uses its segmented `std::deque`.

The current revision is `cd8f9ab` with the growth implementation from `6474bcb`; the previous is `2d480f2`. Both compiled the same wrapped clients using their own compiler, runtime and deque implementation. The independent oracle agreed with all 1,728 samples. The 72 allocation audits checked balanced frees on all arms and exact two-word payload counts in the owning cases. Each entry is the median within-block elapsed-time ratio from 24 balanced blocks, four complete lifecycles per sample. Brackets give inclusive quartiles. [Raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-gap/results/timings.tsv) · [Allocation audits](results/allocations.tsv) · [Environment](results/environment.json)

| Elements | Contents | Head before growth | Vive/previous [IQR] | Vive/Rust [IQR] | Vive/C++ [IQR] |
|---:|---|---|---|---|---|
| 4,096 | Record | Repeated growth | 0.887 [0.865–0.892] | 1.063 [1.053–1.075] | 1.006 [0.993–1.014] |
| 65,536 | Record | Repeated growth | 0.917 [0.900–0.933] | 1.120 [1.089–1.141] | 0.997 [0.976–1.020] |
| 4,096 | Word | 0 | 0.374 [0.371–0.377] | 1.041 [0.993–1.070] | 0.809 [0.719–0.844] |
| 4,096 | Word | 1/4 | 0.464 [0.458–0.472] | 1.259 [1.222–1.310] | 0.886 [0.852–1.010] |
| 4,096 | Word | 1/2 | 0.418 [0.414–0.425] | 1.174 [1.108–1.199] | 0.876 [0.821–0.937] |
| 4,096 | Word | 3/4 | 0.378 [0.374–0.383] | 1.189 [1.152–1.220] | 0.785 [0.748–0.831] |
| 65,536 | Word | 0 | 0.397 [0.393–0.404] | 1.093 [1.088–1.118] | 1.060 [1.003–1.083] |
| 65,536 | Word | 1/4 | 0.500 [0.496–0.510] | 1.337 [1.320–1.344] | 0.939 [0.932–0.975] |
| 65,536 | Word | 1/2 | 0.443 [0.435–0.453] | 1.160 [1.144–1.180] | 1.042 [1.019–1.055] |
| 65,536 | Word | 3/4 | 0.397 [0.390–0.407] | 1.197 [1.186–1.216] | 1.024 [0.976–1.045] |
| 4,096 | Owner | 0 | 0.987 [0.970–0.996] | 1.081 [1.064–1.099] | 1.071 [1.065–1.087] |
| 4,096 | Owner | 1/4 | 1.042 [1.027–1.057] | 1.140 [1.124–1.149] | 1.210 [1.201–1.223] |
| 4,096 | Owner | 1/2 | 1.023 [1.014–1.029] | 1.120 [1.104–1.139] | 1.264 [1.251–1.278] |
| 4,096 | Owner | 3/4 | 1.015 [0.992–1.019] | 1.143 [1.113–1.150] | 1.179 [1.161–1.191] |
| 65,536 | Owner | 0 | 0.971 [0.948–0.997] | 1.091 [1.061–1.138] | 1.132 [1.112–1.170] |
| 65,536 | Owner | 1/4 | 1.018 [0.994–1.030] | 1.167 [1.142–1.184] | 0.962 [0.953–0.981] |
| 65,536 | Owner | 1/2 | 0.992 [0.978–1.009] | 1.133 [1.107–1.149] | 1.063 [1.053–1.081] |
| 65,536 | Owner | 3/4 | 0.974 [0.963–0.997] | 1.142 [1.108–1.167] | 1.080 [1.043–1.093] |

## Outlining checked storage relocation with Clang 18

The same library and callers ran with the compiler at `ee7c677e` and `60ff081f`. The latter keeps a worker that reserves and relocates the same backing out of the hot loop on optimized x86-64 Clang. Each workload fills a deque with 65,536 items, rotates half of them, appends one item, drains alternating ends and releases the container. The C++20 control uses libstdc++ `std::deque`. All three programs used Clang 18.1.3 with `-O3 -march=x86-64-v3` on an Intel Xeon Platinum 8573C.

| Element | Link order | Previous Vive (µs) | Outlined Vive (µs) | C++ (µs) | Paired Vive / C++ |
| --- | --- | ---: | ---: | ---: | ---: |
| Word | Driver first | 428.4 | 265.3 | 278.6 | 0.943 |
| Word | Worker first | 432.8 | 265.8 | 279.3 | 0.951 |
| Owned word pair | Driver first | 2,571.5 | 2,265.5 | 2,627.9 | 0.860 |
| Owned word pair | Worker first | 2,585.1 | 2,273.8 | 2,667.3 | 0.865 |

Each row covers all six program orders. Every accepted batch spent at least 98% of its elapsed interval on CPU, with zero busy ticks on the parked sibling. Twenty-four of 25 groups passed. The ratios are medians of within-group ratios. The complete word workload executed 7,255,328, 4,732,191 and 3,258,405 guest instructions for previous Vive, outlined Vive and C++ respectively. The owned workload executed 28,950,157, 26,754,714 and 31,572,450. [All samples, including pilots and the rejected group](results/clang-storage-relocation.tsv)

The first placement rule also outlined the capacity test inside `reserve_gap`, which made repeated calls with sufficient capacity slower. The final compiler at `ad17a936` outlines a relocation worker only when its first instruction reserves the same backing. It emitted byte-identical executables for all 12 timed deque programs and both link orders in the table above.

The sparse client calls the actual library 65,536 times. With no growth, previous/final Clang programs both used 1,715,528 instructions. Growing once every 256 calls took 2,130,688 in both. The broader rule used 2,497,869 and 3,311,244 on those inputs. The oracle checked the retained item’s position after all 256 insertions. [Sparse client](reserve_loop.vive)
