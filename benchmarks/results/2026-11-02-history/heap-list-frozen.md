# Owning heap iteration and linked-list clearing

The pre- and post-unification compilers produced byte-identical objects, marked executables and elapsed executables for both operations. Across 16 original inputs and two independent 16-block runs on a Xeon Platinum 8573C, only the empty owning heap was consistently slower than Clang++. All seven populated heap inputs and all seven populated list inputs had lower Vive median times than both Clang++ and Rust in both runs. The empty list took approximately the same time in all four implementations. [Paired samples, instructions and owner witnesses](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/heap-list-frozen.json.gz)

| Original input | Post-unification Vive | Clang++ 18 | Rust 1.88 |
|---|---:|---:|---:|
| Empty heap, four cursor selections | 11.30 / 11.19 ns | 7.91 / 7.93 ns | 11.28 / 11.05 ns |
| 127 heap owners, cloned mixed-direction cursor | 3.99 / 4.46 µs | 4.87 / 5.45 µs | 4.68 / 5.27 µs |
| Clear 255 owners after removal and refill | 1.61 / 1.64 µs | 2.87 / 2.88 µs | 2.84 / 2.84 µs |
| Clear 1,023 owners after removal and refill | 6.54 / 6.72 µs | 11.32 / 11.25 µs | 10.96 / 11.05 µs |

Each cell gives the two seed medians per operation. Heap timing includes construction, insertion, iterator selection and destruction, with a common batch loop that checks success and accumulates each frame. List timing starts after building and refilling the owner and stops immediately after each clear. For the 255-owner list, all implementations released the same 255 two-word payloads in the same order. Core retained its two arenas until outer destruction. Clang++ and Rust each freed 255 additional list nodes during the measured clear. [Scope and reproduction](../../studies/stdlib/heap_list_regions/frozen/README.md)

## Empty heap

Vive took 1.420× and 1.411× the Clang++ time on the empty heap. The original single-call Vive mark counted 760 instructions. Binding the dynamic imports before the mark reduced this to 131. The heap releases its unallocated buffer with `free(NULL)`, which resolves `free` on the first call. A runtime control that skips this call counted 127 instructions and took 10.32 / 10.60 ns. It also slowed the nine- and 63-owner traces by 5.6–7.0% in both seeds. [Runtime control](../../studies/stdlib/heap_list_regions/frozen/empty-buffer-release.patch)

A checked source control returns the zero frame as soon as the heap size is known to be zero. It counted 39 instructions and took 1.96 ns in both seeds. Its results and release ledgers matched all eight original heap histories and all 1,068 iterator prefixes. None of the seven populated histories showed a repeatable 5% slowdown across the two 32-block control runs. The next experiment is an empty-size specialization in a shipping caller that actually queries an exhausted owning iterator. [Checked source control](../../studies/stdlib/heap_list_regions/frozen/empty-heap-return.patch) · [Heap and queue investigation](https://github.com/vive-code-lang/vive/issues/105)

## Historical comparison

The frozen executables reproduced every original selected Vive and Rust count and output across the 16 inputs. The separate historical studies retain all 32 heap and 64 list counts across their original source treatments. Clang++ adds a third independent implementation. The heap's first words are unique on these inputs, so Clang++'s first-word comparator gives the same order as the full owner comparisons in Core and Rust. The heap verifier checks the returned owner tag and remaining length at every prefix against the original pointer oracle.

The ordinary cached defaults took 0.44 s for heap and 0.51 s for list, including all ownership checks and four physical instruction measurements each. The full four-arm instruction grids took 1.97 s and 1.91 s respectively. Both default and full modes preserve the original marker boundaries. [Original source treatments and physical traces](../../studies/stdlib/heap_list_regions/README.md)
