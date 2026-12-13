# Vector of owned records

Compare ordinary growth and reservation with the same 4,096 records using `vector-owned-grow` and `vector-owned-reserved`. The historical study below also tests a larger population and counts allocations separately. [Run a collection comparison](../collections/README.md#measure-a-change) · [Case definition](../../../benchmarks/cases/stdlib/vectors/std_vector_owned/case.toml)

This benchmark times a whole vector lifecycle, including destruction. Each record contains a 64-bit tag and owns a separate two-word heap allocation. A growing vector starts at capacity four; a reserved vector starts at `max(4, n)`. The C++20 control uses `std::vector` of move-only records with an owned array and its length. The Rust control uses `Vec` of records with a `Box<[u64]>`. The [Vive workload](workload.vive) moves each entry into a generic vector. A `using` scope releases each popped payload and, at function exit, the vector with its remaining entries. The [ownership cases](ownership.vive) also exercise explicit disposal and recovery of a refused entry.

For each insertion index `i`, push the record `{tag: i, payload: [i ^ 90, i + 17]}`. Pop half the records (rounding down) in reverse insertion order. Fold the tag and both payload words into a wrapping digest with `d = 33*d + word`, and drop the popped record. Destroy the vector with the other half still inside it. Thus the comparisons include growing and moving the outer storage, independent payload allocation, extracting a moved value and dropping the initialized prefix. They do not time arbitrary record layouts, random-access traversal or a program's startup.

## Results

At 65,536 records, the growing Vive vector took 1.027× Rust’s time and 0.844× C++’s time. With capacity reserved, it took 1.065× Rust’s time and 0.963× C++’s. These are paired measurements of this workload on one Linux machine.

| Records | Capacity | Vive (ms) | C++ (ms) | Rust (ms) | Vive/C++ [IQR] | Vive/Rust [IQR] |
| ---: | --- | ---: | ---: | ---: | --- | --- |
| 4,096 | Growing | 0.103 | 0.124 | 0.101 | 0.834 [0.816–0.844] | 1.021 [1.009–1.034] |
| 4,096 | Reserved | 0.098 | 0.107 | 0.097 | 0.909 [0.897–0.927] | 1.009 [0.990–1.022] |
| 65,536 | Growing | 1.660 | 1.989 | 1.631 | 0.844 [0.815–0.894] | 1.027 [0.989–1.080] |
| 65,536 | Reserved | 1.667 | 1.736 | 1.588 | 0.963 [0.955–0.999] | 1.065 [1.015–1.097] |

[All 288 raw samples](timings.tsv) · [Allocation counts](allocations.tsv) · [Machine and compilers](environment.json) · [Vive](workload.vive) · [C++](records.cpp) · [Rust](records.rs)

The run used CPU 30 of an Intel Xeon Platinum 8573C with glibc 2.39 on October 25, 2026. Vive and C++ used Clang 18.1.3; C++ used libstdc++ 14. Rust used rustc 1.88.0 (LLVM 20.1.5). All three targeted `x86-64-v3` at optimization level 3. In the untimed growing run at 65,536 records, Vive and Rust each allocated 65,536 payloads plus one backing allocation and resized it 14 times. C++ used 15 backing allocations across the same growth steps. Each implementation freed everything. The allocator saw `calloc` for Vive’s payloads and `malloc` for the controls. The timed allocations succeeded; the separate [ownership suite](check.py) exercises refused allocations and checked failure exits.

## Reproduce

Run from `core/` with its pinned Lean toolchain, Clang, Clang++ and Rust. Set `BENCH_CPU` to an available CPU in the Linux affinity mask. The timing command below writes its own tables.

```sh
lake build
python3 bench/owned-vector/check.py --sanitize
python3 bench/owned-vector/run.py --out /tmp/vive-owned-vector --cpu "$BENCH_CPU"
```

All three optimized binaries call an extern function with the same scalar ABI. The common C driver times repeated full invocations with no I/O inside the clock and no allocator instrumentation or Vive histories in the timing binaries. Python checks the returned digest for every timing sample and separately checks zero, odd, boundary and large sizes in both capacity modes. At sizes up to 33 the checked Vive interpreter must agree too. On Linux with glibc, a second build interposes allocation calls in an untimed run, checks that at least one 16-byte allocation occurred per record and that allocation/free counts match, and reports reallocations separately.

The runner visits all six language orders once per six paired blocks and shuffles the workload order. The default uses 24 blocks of eight invocations at 4,096 and 65,536 records. It writes raw nanoseconds and digests to `timings.tsv`, untimed counters to `allocations.tsv`, and toolchain/target information to `environment.json`. Ratios are the median of per-block Vive/control ratios; bracketed endpoints are the paired interquartile range. Lower is faster.
