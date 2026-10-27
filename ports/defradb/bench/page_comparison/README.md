# Byte comparison in DefraDB backward pagination

With the eight-byte comparator, median time ratios for the three scanned queries ranged from 1.0007 to 1.0040 relative to the scalar implementation. With four bounds checks removed from the word implementation, the ratios ranged from 0.9985 to 1.0029. All six primary interquartile ranges included parity. The word implementation added 320 bytes of executable text to the complete server. Removing the checks recovered 128 bytes.

Both studies ran production-profile Rust DefraDB servers with a Vive pagination component. The library study used compiler `6c268e2a58ff7b317d61c9997bcb27702741d391` for the old scalar body and the new word body. The bounds study kept that word body at `e72de58ae26c60e4d8e3e9fcf0009c9714cc3914` and compared the same compiler with `2bb887e04be8944c4742d7e205776666086bc988`. Both studies timed a pristine Rust server. The bounds study reused the exact Rust and original word executables and collected fresh timings for all three arms. [Library source and Lean checks](../../../../core/bench/byte-order/README.md)

| Query | Word/scalar, library study | New/old compiler, bounds study |
| --- | ---: | ---: |
| SlowRows last 1 | 1.0040 [0.9991, 1.0076] | 0.9985 [0.9942, 1.0047] |
| SlowRows last 64 | 1.0007 [0.9941, 1.0048] | 1.0029 [0.9957, 1.0050] |
| SlowRows last 1024 | 1.0012 [0.9957, 1.0083] | 1.0013 [0.9959, 1.0090] |
| FastRows last 1 | 1.0062 [0.9662, 1.0208] | 0.9969 [0.9824, 1.0376] |
| FastRows last 64 | 1.0043 [0.9960, 1.0137] | 0.9977 [0.9896, 1.0038] |
| FastRows last 1024 | 1.0011 [0.9980, 1.0032] | 1.0043 [1.0017, 1.0112] |

Values are medians of paired time ratios with inclusive first and third quartiles across 12 blocks. Below one means the candidate took less time. The candidate/Rust median was above one for every scanned case. The ratios were 1.013–1.017 in the library study and 1.011–1.015 in the bounds study. The modest slowdown on FastRows last 1024 in the second study occurred on an indexed control. The instruction trace covers last 64 only.

## Executed paths and size

Each native arm passed a separate, untimed observation on its normal stripped server. SlowRows last 64 made 2,050 calls to `Page_scan` and one to `Page_finish_slow`. A one-shot instruction breakpoint observed a byte comparison in the scalar arm and an eight-byte comparison in each word arm. FastRows last 64 made 65 calls to `IndexedScan_append` and skipped `Page_scan`. All observed responses matched the fresh Rust oracle.

| Stripped server | File bytes | ELF `.text` bytes |
| --- | ---: | ---: |
| Pristine Rust | 60,436,120 | 47,111,008 |
| Scalar library on the original compiler | 60,447,088 | 47,119,712 |
| Word library on the original compiler | 60,447,472 | 47,120,032 |
| Word library after bounds-check removal | 60,447,344 | 47,119,904 |

In the second study, only `Page_scan.o` among the 14 native archive members changed. The input ABI, Rust Slot adapter and library procedure remained the same. The compiler removed two eight-byte extent checks and two scalar-tail index checks.

## Method and data

The Rust source was `76e33a06a85d4e5108a59f2aac92070df70e51de`. Rust/Cargo 1.99.1 built for x86-64 Linux with optimization level 3, full LTO, one codegen unit, overflow checks and stripped symbols. Clang 18 compiled the generated C with `-O2 -fPIC`. All native arms used the same per-call Rust Slot adapter for the Page component.

Each study created a new Rust-written store with 2,051 documents in each of two collections. The six GraphQL queries paged backward before fixed cursors, requested 1, 64 or 1,024 documents, and returned ordered document fields and page information. SlowRows used the scan and FastRows used the rank index. Each normal product passed all six queries before timing.

Each study ran 216 fresh servers in 12 balanced blocks. Every case ran all three arms in each block, with all six arm orders used twice. The case order rotated. Each server opened its own copy of the closed store and received three warm requests and twelve measured requests on one connection. The client clock covered sending the HTTP request, socket-address capture and reading the full response. Server startup, JSON validation and evidence compression fell outside that clock. The runner pinned the server and client to separate physical cores and reserved each sibling thread. It reused the operating-system cache across servers, and shared-host background activity remained possible.

All 3,240 complete responses per study matched both the fresh and historical typed, ordered bodies. All 216 servers per study exited normally. Each time in the data file is the median of the twelve measured durations from one server, in nanoseconds. Compute ratios within the same study, case and block. The private harness, generated fixture and original response bodies are external dependencies for rerunning the HTTP workload. The published table and script reproduce the paired statistics. [Block medians](blocks.tsv) · [Calculation](summarize.py)

```sh
python3 ports/defradb/bench/page_comparison/summarize.py
```
