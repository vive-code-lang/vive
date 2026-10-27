# Native loops

These historical measurements use `kernelC`, a specialized Lean model/DSL-to-C emitter, rather than the ordinary `nativeC FILE` compiler for `.vive` procedures. They do not establish that these algorithms were implemented in ordinary Vive. C rendering, host adapters and the native toolchain remain separate trust boundaries.

The emitted AXPY function had exactly the same machine-code bytes as the C++
function in both builds. Across the four long-slice stock compiler cases, paired median
Vive times ranged from 0.989× to 1.000× C++ and 0.979× to 1.028× Rust. All
three implementations vectorized. With the same statically admitted spans
these loops can run at comparable speed. The spread of individual runs on this
shared host is too large to resolve a few percent of timing difference reliably.
At 23 words the default builds diverge. The short-slice experiment below
measures the cost of a scalar remainder and the size of a vectorized one.

| Stock build | Words | Vive ns/word | C++ ns/word | Rust ns/word | Vive/C++ | Vive/Rust |
|---|---:|---:|---:|---:|---:|---:|
| Affine | 4,093 | 0.047 | 0.048 | 0.045 | 0.996 [0.861, 1.113] | 1.022 [0.900, 1.150] |
| Affine | 1,048,573 | 0.133 | 0.138 | 0.135 | 1.000 [0.921, 1.059] | 0.992 [0.907, 1.105] |
| AXPY | 4,093 | 0.051 | 0.053 | 0.050 | 0.992 [0.912, 1.076] | 1.028 [0.884, 1.131] |
| AXPY | 1,048,573 | 0.271 | 0.270 | 0.271 | 0.989 [0.907, 1.063] | 0.979 [0.944, 1.076] |

| Shared LLVM 22 optimizer | Words | Vive ns/word | C++ ns/word | Rust ns/word | Vive/C++ | Vive/Rust |
|---|---:|---:|---:|---:|---:|---:|
| Affine | 4,093 | 0.043 | 0.045 | 0.047 | 0.973 [0.827, 1.058] | 0.977 [0.832, 1.083] |
| Affine | 1,048,573 | 0.134 | 0.131 | 0.140 | 1.002 [0.929, 1.068] | 0.975 [0.898, 1.054] |
| AXPY | 4,093 | 0.052 | 0.051 | 0.053 | 0.999 [0.889, 1.072] | 1.011 [0.907, 1.058] |
| AXPY | 1,048,573 | 0.271 | 0.271 | 0.263 | 0.995 [0.926, 1.113] | 1.023 [0.941, 1.099] |

Each absolute time is a median. Each ratio is the median of 30 within-block
ratios. Brackets give the observed middle 24 ratios after trimming three at
each end. Values above 1 mean Vive took longer. All 30 blocks are included
in the medians and [raw timings](timings.tsv).

## Code size

| Build | Language | Affine symbol, B | AXPY symbol, B | Linked .text, B | Stripped ELF, B |
|---|---|---:|---:|---:|---:|
| Stock | Vive | 187 | 168 | 1,864 | 14,336 |
| Stock | C++ | 198 | 168 | 1,880 | 14,336 |
| Stock | Rust | 286 | 245 | 2,037 | 14,376 |
| Shared | Vive | 187 | 184 | 1,880 | 14,336 |
| Shared | C++ | 182 | 184 | 1,880 | 14,336 |
| Shared | Rust | 286 | 245 | 2,037 | 14,376 |

Symbol sizes count each linked function's instructions and internal padding.
For affine, all three stock builds process 32 words per main vector iteration.
Rust also emits a four-word vector loop for the remainder. The two Clang
outputs handle the remainder one word at a time.
The executables include the same separately compiled C driver, startup code,
ELF metadata and section alignment. They link dynamically to libc. No Vive,
C++ or Rust runtime is used by these functions. Executable size for a language
application with allocation, cancellation, cleanup or task scheduling remains open.

## Reproduce

From the project root on x86-64 Linux, choose an available logical CPU and run

```sh
python3 bench/kernels/run.py --cpu 42 /tmp/vive-measure
```

The [runner](run.py) builds the Lean executable and captures the C it actually
emits. All builds use `-O3`, x86-64-v3 and static relocation for the kernel
objects. The stock case uses Clang/Clang++ 18.1.3 and rustc 1.95.0
(LLVM 22.1.2). The second case feeds each frontend's pre-LLVM-pipeline bitcode
through the same LLD/LLVM 22.1.2 full-LTO pipeline. All kernel objects link
against the same driver with GNU ld 2.42, section GC and build IDs off.
The runner writes the translation unit, bitcode, objects, stripped binaries
and both result TSVs to its output directory.

The October 24, 2026 run used one logical CPU (42, SMT sibling 43) of an Intel
Xeon Platinum 8573C. The 4,093-word case fits in L1 data cache for both loops.
The larger case exceeds the core's L2 and fits in the shared last-level cache.
Within each six blocks all six orders of the three languages occur exactly
once per kernel, input length and pipeline. Each timing covers about 134
million word updates after one warm-up pass. Initialization, verification,
process startup and I/O happen outside the timer.

The affine update computes `x = x * mul + add` modulo 2³². AXPY adds a
disjoint input times a scalar to each destination word, also modulo 2³². The
Rust ABI wrappers pass slices to safe iterator implementations. The C++ AXPY
function receives disjoint pointers via Clang's `__restrict`. Every measured
run checks every output, the unmodified AXPY input and an upper guard word
against a scalar recurrence. A further 108 calls cover zero length and tails
around vector boundaries across the six binaries. The caller supplies valid,
live slices. The timings cover execution inside the admitted call and exclude
any dynamic work a foreign caller needs to establish those premises.

## Short slices and SIMD remainders

Below 32 words, Clang's default output goes straight to its scalar loop. Rust
also has a four-word SIMD loop. A [prospective test](short-slices.tsv) at 23
words found stock Vive/Rust time ratios of **1.406× for affine** and
**1.200× for AXPY**. At 32 words those ratios were 1.007× and 1.010×. With
the shared LLVM 22 pipeline the 23-word gap was also present, at 1.465× and
1.234×.

We then changed one backend policy on the unchanged emitted C. Clang 18's
`-mllvm -epilogue-vectorization-minimum-VF=4` lets it consider vectorizing
remainders for more loops. It selected a four-word vector path for both. All
24 orders of modified Vive, default Vive, stock C++ and stock Rust ran
once for every case. The following medians are from within-block ratios. Each
invocation repeatedly updates the same hot slice. This includes native call
overhead and dependencies between updates. [Paired timings](epilogue.tsv)

| Words | Affine, modified/default | Affine, modified/Rust | AXPY, modified/default | AXPY, modified/Rust |
|---:|---:|---:|---:|---:|
| 3 | 1.027 | 0.955 | 0.987 | 0.768 |
| 7 | 1.235 | 1.005 | 0.813 | 0.744 |
| 15 | 0.617 | 1.015 | 0.614 | 0.795 |
| 23 | 0.737 | 1.070 | 0.643 | 0.785 |
| 31 | 0.698 | 1.265 | 0.578 | 0.984 |
| 32 | 1.010 | 0.978 | 0.975 | 0.995 |
| 35 | 0.999 | 0.980 | 1.039 | 0.833 |
| 4,093 | 0.995 | 0.999 | 0.974 | 1.012 |
| 1,048,573 | 0.989 | 0.968 | 0.998 | 1.002 |

Lengths 3, 7, 15, 31 and 35 were selected before timing the modified build.
At 23 words, the central 20 of 24 modified/default ratios were
0.709–0.823 for affine and 0.589–0.686 for AXPY. At seven words, modified
affine took 1.045–1.413× the default time in the central 20. At 31 words
modified affine still took 1.139–1.365× Rust's time in the central 20.

The new path increases the affine symbol from 187 to 235 B and AXPY from 168
to 248 B. Combined symbol size increases 36%. Linked .text grows by 128 B,
and the stripped driver remains 14,336 B because of ELF layout. We kept
the compact default for this workbench. A workload dominated by 15–31-word
AXPY calls has a reason to select the larger version. Both use the same
types and admission proof.

```sh
python3 bench/kernels/run.py /tmp/vive-short --cpu 42 --words 23 32
python3 bench/kernels/run.py /tmp/vive-epilogue --cpu 42 --epilogue --words 3 7 15 23 31 32 35 4093 1048573
```

## Generic code growth

The [typed query model](../../Vive/Shape.lean) justifies sharing the body of
`length[T]` across record types. For `bytes[T]`, the result depends on record
width. We instantiated each query for packed records of widths 1 through N,
published an array of function pointers and called every entry. This forces
the implementations to stay reachable. The [36 builds](shapes.tsv) compare
the emitted code with C++ templates and Rust generics.

| Query | Types | Vive bodies / bytes | C++ bodies / bytes | Rust bodies / bytes | Table + relocations, B |
|---|---:|---:|---:|---:|---:|
| Length | 1 | 1 / 4 | 1 / 4 | 1 / 4 | 8 + 24 |
| Length | 8 | 1 / 4 | 8 / 32 | 1 / 4 | 64 + 192 |
| Length | 32 | 1 / 4 | 32 / 128 | 1 / 4 | 256 + 768 |
| Bytes | 1 | 1 / 4 | 1 / 4 | 1 / 4 | 8 + 24 |
| Bytes | 8 | 8 / 57 | 8 / 57 | 8 / 57 | 64 + 192 |
| Bytes | 32 | 32 / 297 | 32 / 297 | 32 / 297 | 256 + 768 |

The table counts distinct callable addresses and the sum of their symbol
sizes with linker folding off. With `--icf=all` LLD also shares the C++
length functions across all types. With 32 types this reduces its length
library's .text from 500 B to 4 B including alignment, matching Vive and
Rust. Linker folding leaves the byte query counts unchanged.
This comparison treats a call's returned size as its observable behavior.
Vive permits multiple nominal instantiations to share a callback address
here. Full identical-code folding is appropriate only when distinct function
addresses need not be observable. The Lean theorem proves equality of query
results.

Vive's stripped shared library for length grows from 1,992 B to 2,984 B
between 1 and 32 types even with a single four-byte function. The registry
requires an additional 31 pointer slots and 31 ELF relocation records.
Dispatch through this particular registry costs 32 bytes per exposed type in
the file. Direct monomorphic calls do not require this registry.

Run `python3 bench/kernels/shapes.py /tmp/vive-shapes` to repeat. The [runner](shapes.py)
uses stock O3 frontends and LLD 22.1.2, position-independent x86-64-v3
objects, function sections, section GC and a shared library without startup
code. It calls each slot with valid lengths 0, 1 and 19 after stripping the
library and records .text, table, relocation and whole-file sizes. Proofs of
sharing here cover two shape queries. Other generic operations may depend on
drop behavior, alignment, calling convention or user-provided code.
