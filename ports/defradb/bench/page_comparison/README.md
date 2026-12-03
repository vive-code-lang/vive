# Estimate the HTTP cost of byte comparisons in backward pages

Two studies changed the byte comparison used by a scanned DefraDB page. The first replaced a scalar comparison with an eight-byte comparison. The second removed four bounds checks from the generated word comparator. Across the three scanned query sizes, all six paired interquartile ranges for request time included parity. The word comparator added 320 bytes to the complete server’s executable text, and removing the checks recovered 128 bytes. [Library source and Lean checks](../../../../core/bench/byte-order/README.md)

## Recompute the paired ratios

From the Vive repository root, use Python 3.8+ to read the [recorded block medians](blocks.tsv). The [summary script](summarize.py) needs only the standard library.

```sh
python3 ports/defradb/bench/page_comparison/summarize.py
```

The output has 24 rows, one for each study, query and denominator. In a given block, `candidate/baseline` compares the changed server with its predecessor, and `candidate/rust` compares it with a pristine Rust server. Each input time is the median of twelve requests to one server, in nanoseconds. The script divides the two medians within each block, then reports the median and inclusive quartiles of those twelve ratios. `candidate_lower` counts the blocks in which the candidate took less time. For example, `library / SlowRows-last-64 / candidate/baseline` gives `1.000652 [0.994146, 1.004799]` and `6/12`.

The checked-in data supports this recalculation. Running the original HTTP workloads requires the external harness, generated store and original response bodies.

## Compare the two changes

| Query | Eight-byte / scalar, library study | Fewer checks / original compiler, bounds study |
| --- | ---: | ---: |
| SlowRows last 1 | 1.0040 [0.9991, 1.0076] | 0.9985 [0.9942, 1.0047] |
| SlowRows last 64 | 1.0007 [0.9941, 1.0048] | 1.0029 [0.9957, 1.0050] |
| SlowRows last 1,024 | 1.0012 [0.9957, 1.0083] | 1.0013 [0.9959, 1.0090] |
| FastRows last 1 | 1.0062 [0.9662, 1.0208] | 0.9969 [0.9824, 1.0376] |
| FastRows last 64 | 1.0043 [0.9960, 1.0137] | 0.9977 [0.9896, 1.0038] |
| FastRows last 1,024 | 1.0011 [0.9980, 1.0032] | 1.0043 [1.0017, 1.0112] |

`SlowRows` scanned the collection and `FastRows` used the rank index. The median candidate/Rust ratios for the scanned cases ranged from 1.013 to 1.017 in the library study and from 1.011 to 1.015 in the bounds study. The bounds study’s slowdown for `FastRows last 1,024` occurred on an indexed control. The instruction trace covered the 64-document page.

## Executed paths and size

An untimed observation on each normal stripped server traced 2,050 calls to `Page_scan` and one to `Page_finish_slow` for `SlowRows last 64`. A one-shot instruction breakpoint observed a byte comparison in the scalar arm and an eight-byte comparison in each word arm. For `FastRows last 64`, the server made 65 calls to `IndexedScan_append` and skipped `Page_scan`. The observed responses matched the fresh Rust oracle.

| Stripped server | File size (bytes) | ELF `.text` size (bytes) |
| --- | ---: | ---: |
| Pristine Rust | 60,436,120 | 47,111,008 |
| Scalar library on the original compiler | 60,447,088 | 47,119,712 |
| Word library on the original compiler | 60,447,472 | 47,120,032 |
| Word library after bounds-check removal | 60,447,344 | 47,119,904 |

Both library arms used compiler `6c268e2a58ff7b317d61c9997bcb27702741d391`. The bounds study held the word body at `e72de58ae26c60e4d8e3e9fcf0009c9714cc3914` and compared that compiler with `2bb887e04be8944c4742d7e205776666086bc988`. Only `Page_scan.o` among the 14 archive members changed. The compiler eliminated two eight-byte extent checks and two scalar-tail index checks. Both studies used the same input ABI and per-call Rust Slot adapter. The second reused the exact pristine Rust and original word binaries and collected fresh timings for all three arms.

## Method and data

Rust/Cargo 1.99.1 built DefraDB `76e33a06a85d4e5108a59f2aac92070df70e51de` for x86-64 Linux with optimization level 3, full LTO, one codegen unit, overflow checks and stripped symbols. Clang 18 compiled the generated C with `-O2 -fPIC`.

Each study began with a new Rust-written store holding 2,051 documents per collection. The six GraphQL queries paged backward before fixed cursors. They returned ordered document fields and page information for 1, 64 or 1,024 requested documents. All three products passed all six cases before timing.

For each case the runner used all six arm orders twice over twelve blocks and rotated the case order. Each server opened a private copy of the closed store and received three warmups and twelve timed requests on one connection. The client clock included sending the request, capturing the socket address and reading the response. Startup, JSON validation and evidence compression occurred outside the clock. The runner pinned client and server to separate physical cores and reserved the sibling threads. Servers shared the OS cache and the host could have other background activity.

In each study all 3,240 responses matched the fresh and historical typed, ordered bodies, and all 216 servers exited normally.
