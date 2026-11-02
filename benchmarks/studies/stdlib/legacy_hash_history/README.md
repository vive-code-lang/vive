# Borrowed lookup, cached entry tickets and compact HashSet layouts

These Linux studies run the original checked, Rust and Clang++ clients on their original key, value and ownership histories. Each native child measures its repeated complete collection operation. An independently linked allocator client runs each operand once and returns its complete digest and allocation counts.

| Ordinary study | Timed children | Allocator children | Prepared Xeon duration |
| --- | ---: | ---: | ---: |
| `hash-borrowed-hash-lookup-after-independent-query-owner-release` | 12 | 6 | 0.214 s |
| `hash-cached-occupied-and-vacant-hash-map-entry-tickets` | 16 | 8 | 0.229 s |
| `hash-compact-set-growth-sparse-capacity-and-shuffled-queries` | 40 | 20 | 0.268 s |

Run `./benchmarks/bench study ID` to build and time the 4,096-record representatives. Source preparation requires the historical Git objects, Lean 4.19, Clang and Rust. Set `--cache` for the native products and `--issuers` to reuse a directory containing `REVISION/core/.lake/build/bin/nativeC`. Use `--full` to replay every recorded size, repeat count, participant and order. Use `--frozen --all --seed 349187` for the same source under both shipping compilers, Clang++ and Rust. `--history-only` reads the original tables.

| Original timed operation | Source and roles | Original children | Original allocator rows |
| --- | --- | ---: | ---: |
| Borrowed map and set lookup after releasing the independent query owner | `98758111a`, Rust and Clang++ | 1,152 | 48 |
| Occupied and vacant map tickets with word and owned values | Cached and composed `e7182ba38`, Rust and Clang++ | 1,536 | 64 |
| Reserved and growing ordered sets | Fourfold and doubling growth at `8d1aa9de2`, map-backed `53a1395`, Rust | 384 | 16 |
| Sparse-capacity and growth prototype | Eight-lane fingerprints, two-head doubling, map-backed control and Rust | 384 | 0 |
| Shuffled set construction and queries | Original `5cf47463c` workload patch, dense and map-backed checked sets, Rust and Clang++ | 192 | 16 |
| Ordered and shuffled owning-key read/release | `8ead9ccae`, earlier `f54b0c841` set, Rust and Clang++ | 768 | 32 |

The original runs used 4,096 and 65,536 records. The grouped prototype sums eight per-invocation digests in each timed child. Its independent allocator rows are a new observation. The checked fourfold and doubling sources differ by the single capacity update. The recovered two-head source also regenerates all three retained tag and growth source variants under the original producer.

All six fresh original-source schedules returned their complete expected outputs. The original 176 allocator observations matched all 1,088 recorded digest, allocation, release, resize and allocation-size values. Two independent frozen seeds each returned 832 timed and 208 allocator observations. The saved ten four-language structural hash comparisons and 2,017 matched map-entry process launch/exit pairs retain their original fields.

The [qualification](qualification-linux.json) gives each table, source role, cell count and prepared duration. The [fresh samples](measurements-linux.json.gz) retain every measured process and allocator field. The [original tables](original.json.gz) contain the recorded clocks, allocator rows, hash controls and process ledger.
