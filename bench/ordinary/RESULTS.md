# An ordinary Colang table walk

The ordinary `.co` backend took 10.0% longer than C++ and Rust on 8,191 dependent loads. At 4,194,303 loads its median paired time ratio was 0.987 against C++ and 1.001 against Rust. The stripped executables were within 40 bytes. The Colang application object contained 176–177 more bytes of instructions. [Timings](timings.tsv) · [Sizes](sizes.tsv)

| Steps | Colang median | C++ median | Rust median | Colang/C++ paired time, median [IQR] | Colang/Rust paired time, median [IQR] |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8,191 | 18.082 µs | 16.606 µs | 16.560 µs | 1.100 [1.041–1.167] | 1.100 [1.067–1.139] |
| 4,194,303 | 6.443 ms | 6.542 ms | 6.524 ms | 0.987 [0.954–1.043] | 1.001 [0.954–1.042] |

Each invocation fallibly acquires a zeroed buffer of 4,096 words, fills it with `table[i] = (5*i + 1) mod 4096`, follows the table and updates a wrapping 64-bit digest. Each load supplies the index for the next. All three programs retain bounds-error exits and use the same allocator, receipt accounting and JSON reporter. The C++ and Rust loop bodies use a span and a slice respectively. The clock covers initialization, traversal, release and reporting and excludes process startup. [Colang](walk.co) · [C++](walk.cpp) · [Rust](walk.rs) · [Reference host](host.c)

An independent Python oracle computes each successor arithmetically, without consulting a table. All three outputs agreed with every expected row, release receipt and status, including allocation refusal in both modes. The short case returned cursor `3280` and digest `251982847362870799`. The long case returned cursor `3316` and digest `18185832710699713499`. The short case and both refusal paths also agreed with the Lean interpreter. The long case exceeds its 100,000-step limit. [Runner and oracle](run.py)

The generated loop keeps the dependent load and the bounds test, as do the reference loops. It also writes the cursor, digest and remaining count to stack slots on each iteration. During initialization, it reloads the index and successor after each table store. The reference loops keep those variables in registers and expand initialization four elements at a time. These are observable lowering differences. The timings include both phases and do not assign the short-run difference to one instruction. Running the probe retains object disassembly in the output directory.

The run used CPU 30 of a Xeon Platinum 8573C, with 24 blocks per input. Within every group of six blocks each executable appeared in each possible execution order. The order of short and long cases also varied. Each clock sample held 1,024 short calls or four long calls. The optimized C/C++ compiler was Clang 18.1.3. Rust used rustc 1.95.0 with LLVM 22.1.2. All targets used `x86-64-v3`, the GNU static linker, section garbage collection and the same glibc. The Rust loop uses `core` and links the common C host. The overall size includes that host, runtime and libc. The benchmark records instruction bytes from the application objects separately.

| Artifact | Colang | C++ | Rust |
| --- | ---: | ---: | ---: |
| Application object `.text`, bytes | 593 | 417 | 416 |
| Linked `.text`, bytes | 627,981 | 627,789 | 627,789 |
| Stripped static ELF, bytes | 847,024 | 847,024 | 847,064 |

With the project's Lean toolchain, Clang, rustc and GNU binutils available, run from the repository root. Select an available logical CPU on the measuring host.

```sh
python3 bench/ordinary/run.py --out /tmp/colang-ordinary --cpu 30
```
