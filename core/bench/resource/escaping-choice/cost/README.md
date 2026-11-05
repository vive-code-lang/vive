# Cost of storing and consuming a table of resource choices

The public Core program constructs a table of mandatory one-word or two-word resources. It stores every choice before consuming them in reverse order, combines the payloads into a rolling digest and releases the table. The inline prototype, a Rust enum and a C++ variant perform the same complete operation. The mutable table holds runtime-selected alternatives. The workload measures numeric payloads with explicit consumption. The separate [file/socket experiment](../README.md) exercises real operating-system resources.

| Rows | Arms | Ordinary Core (µs) | Inline prototype (µs) | Rust (µs) | C++ (µs) |
| ---: | --- | ---: | ---: | ---: | ---: |
| 32 | All short | 1.049 | 0.056 | 0.076 | 0.080 |
| 32 | Alternating | 1.111 | 0.060 | 0.086 | 0.101 |
| 32 | Mixed | 1.090 | 0.063 | 0.085 | 0.102 |
| 4,096 | All short | 114.652 | 10.972 | 12.114 | 11.020 |
| 4,096 | Alternating | 119.810 | 11.002 | 11.941 | 12.760 |
| 4,096 | Mixed | 161.268 | 11.433 | 12.175 | 24.186 |
| 65,536 | All short | 1,836.427 | 175.488 | 208.977 | 175.455 |
| 65,536 | Alternating | 1,992.944 | 175.521 | 199.681 | 192.956 |
| 65,536 | Mixed | 2,638.878 | 615.615 | 406.556 | 704.400 |

At 4,096 mixed rows the public Core program made 4,097 allocations requesting 245,968 bytes. Its table stores 48-byte cells, each containing two buffer descriptors, plus one small allocation per payload. The three inline programs each requested a single 98,304-byte block of 24-byte cells. At 65,536 mixed rows the inline prototype still took 1.508 times Rust's time in paired samples (interquartile range 1.467–1.557, slower in all 24 pairs). Same-size cells and equal allocation counts leave a measurable difference in how the compilers build and scan them. [Allocation traces](results/allocations.tsv) · [Paired results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/resource/escaping-choice/cost/results/paired.tsv)

## A scalar construction experiment

Clang's generated union code branches on the pseudo-random arm while constructing the table. Rust's code selects the optional second word with a conditional move and stores three words. Its reverse scan still branches on the discriminant. To test the role of the construction step, two C controls use the same 24-byte layout, same source decoder, same Clang and same 0-or-1 discriminant computed from the 64-bit input. Both write the tag and first word. One writes the second word only on the long arm. The other always writes the already available scalar. Lean proves that, for these scalar layouts, the short arm's observation is independent of what occupies the spare word. This argument applies to storing an already computed scalar. Constructing an owned resource remains an effect on its selected arm. [Scalar controls](flat.c) · [Observation lemma](../Inline.lean)

| Rows | Arms | Original inline (µs) | Conditional write (µs) | Unconditional write (µs) | Rust (µs) |
| ---: | --- | ---: | ---: | ---: | ---: |
| 4,096 | Mixed | 11.431 | 24.918 | 11.481 | 12.144 |
| 65,536 | All short | 175.313 | 175.330 | 175.328 | 207.978 |
| 65,536 | Alternating | 175.524 | 175.490 | 175.430 | 199.777 |
| 65,536 | Mixed | 604.993 | 655.893 | 435.443 | 416.205 |

The large mixed unconditional control took 0.661 of the conditional control's time (interquartile range 0.649–0.668), and 1.049 of Rust's (1.029–1.063, faster in one pair). The conditional layout also regressed at 4,096 mixed rows. The unconditional implementation remains a scalar diagnostic. It is separate from the generic union emitter and the ordinary Core compiler. The two tables are different measurement runs. [Raw scalar measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/resource/escaping-choice/cost/results/scalar-timing.tsv) · [Scalar ratios](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/resource/escaping-choice/cost/results/scalar-paired.tsv)

## Issuer, measurement and ownership

The ordinary program is checked by the unmodified public `3753275b` compiler (nine procedures, 6,034 bytes of generated C). The C prototype uses the constructors and matcher emitted by the Lean model. The scalar experiments are hand-written C. Clang/Clang++ 18.1.3 compiled the C and C++ sources at `-O3 -march=x86-64` with separate translation units and no link-time optimization. Rust 1.95.0 (LLVM 22.1.2) compiled its native enum at optimization level 3 for `x86-64`. The .o files report 834 bytes of text for Core, 907 for the prototype, 1,354 for Rust, and 1,402 for C++ plus 80 bytes of data. Those counts exclude linked allocator, panic, exception and system libraries. [Core source](table.vive) · [Inline client](inline.c) · [Rust](control.rs) · [C++](control.cpp) · [Build versions](results/build.json)

One native driver calls each program with runtime size, seed and arm distribution. Each sample includes allocation, construction, reverse reduction and freeing. It warms the same invocation once before measuring it. The seed changes between blocks and repeats within each sample, so short patterns can train the branch predictor. All 24 permutations of four implementations occur once per shape, with shape order separately shuffled. The primary experiment records 864 wall/thread-time samples covering 2,378,880 measured invocations. The scalar experiment records 384 samples covering 7,296 invocations. All started and ended on logical CPU 92 of the same Intel Xeon Platinum 8573C with its sibling parked. The three primary and two scalar samples whose wall time exceeded thread time by more than 5% are retained. The table gives per-arm medians. Paired intervals use the 25th and 75th percentiles of within-block ratios. [Primary observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/resource/escaping-choice/cost/results/timing.tsv) · [Harness](driver.c)

A separate untimed executable observes allocator calls and injects failures. All 160 cases matched the digest or left the caller's output untouched on refusal, and all acquired blocks were freed. They include four impossible table extents. Thirty-six injected allocation failures refused across the four implementations, and four more calls refused an impossible extent. The Core interpreter also matched 24 small ordinary/refusal cases. The Python digest is independent of the four implementations and checks every timed block. An earlier screening run bounded only the synthetic driver input sizes. The reported cohort uses explicit extent checks in the C and C++ controls and includes the maximum-word refusal. [Reference rows](results/reference.tsv) · [Reproducer](measure.py)

Run with the matching Lean toolchain, Clang 18, C++ headers and Rust available. Allocate a single CPU and use the same CPU for all invocations.

```sh
python3 bench/resource/escaping-choice/cost/measure.py /path/to/built/core /tmp/vive-choice-cost
```

