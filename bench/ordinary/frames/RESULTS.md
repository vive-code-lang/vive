# Does `restrict` on a procedure frame help the table walk?

Adding `restrict` to the generated procedure's frame pointer produced **identical machine code**. The original and candidate application objects each contained 593 bytes of instructions. The stripped standalone executables were byte-for-byte identical, and the complete `.text` of both timed executables was identical. The extra scalar stores observed in the original walk remain. [Source change](source.diff) · [Disassembly and binary comparison](assembly.txt) · [Sizes](sizes.tsv)

| Input | Original Colang | Candidate Colang | C++ | Rust | Candidate/original paired median [IQR] |
| --- | ---: | ---: | ---: | ---: | ---: |
| 8,191 steps | 17.298 µs | 17.329 µs | 16.053 µs | 15.891 µs | 1.014 [0.967–1.063] |
| 4,194,303 steps | 6.262 ms | 6.340 ms | 6.310 ms | 6.310 ms | 1.003 [0.976–1.039] |

Each input ran in 48 paired blocks on CPU 30 of the same Xeon Platinum 8573C. All 24 execution orders of the four binaries appeared twice. Ratios compare elapsed time within a block. The variation between identical instruction streams measures run-to-run noise in this experiment. On the short case the candidate/C++ and candidate/Rust median ratios were 1.085 and 1.073. On the long case they were 1.003 and 1.005. [384 raw samples](timings.tsv) · [Original three-program study](../RESULTS.md)

Clang 18 added alias-scope metadata to accesses derived from the frame and noalias metadata to its read of the `co_branch` global. The element accesses through the separately loaded `owner.cells` pointer had no such metadata. The compiler generated the same bounds checks, stack stores and dependent table loads in both versions. The linked C and Rust references, compiler flags, allocator, reporting and clock were held fixed. [LLVM IR excerpts](ir.txt) · [Frame ABI and conformance](ABI.md)

The runner checked every output row and receipt against the independent recurrence for both inputs and both allocation-refusal paths. The short input and both refusal cases also matched the Lean machine. Reproduce from the repository root, replacing `30` with an available CPU if needed.

```sh
python3 bench/ordinary/run.py --frames --out /tmp/colang-ordinary-frames --cpu 30 --blocks 48
```
