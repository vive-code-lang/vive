# Linking Vive policies into stored DefraDB queries

Making the Vive limit and backward-cursor policies visible to the linker produced mixed changes in full HTTP query latency. With the same linker-plugin settings, the paired interquartile range for Vive bitcode versus generated scalar Rust included one in 22 of the 24 query and phase combinations. The two exceptions went in opposite directions.

| Stored query and phase | Numerator / denominator | Median ratio | Paired IQR | Median difference per request |
| --- | --- | ---: | ---: | ---: |
| Keyed cursor before rank 4,096, first request | Plugin bitcode / plugin scalar | 1.0270 | 1.0070–1.0596 | +85.0 µs |
| Legacy cursor before rank 4,096, repeated requests | Plugin bitcode / plugin scalar | 0.9943 | 0.9830–0.9997 | −135.6 µs |
| Offset page, repeated requests | Ordinary native / ordinary scalar | 1.0139 | 1.0038–1.0280 | +273.5 µs |
| Legacy cursor before rank 4,096, repeated requests | Plugin bitcode / plugin native | 0.9801 | 0.9677–0.9915 | −489.1 µs |

Each ratio divides the first arm's wall time per completed request by the second arm's time in the same block. Each cell has 30 pairs. Both bitcode/scalar exceptions kept their direction in each of the three ten-block cycles. Ordinary native versus ordinary scalar included one in the other 23 cells. The intervals describe the observations. The study did not set an equivalence margin. All six planned contrasts, three metrics and per-cycle results are included in the tables. [Paired results](paired.tsv) · [Absolute times](absolute.tsv)

## Workload and products

One closed DefraDB store contained 8,194 documents across four collections. The 12 queries exercised limits, offsets, exhausted and zero limits, and backward pagination with real ranked indexes and cursor tokens. Each of 360 case/block groups ran all five release products in balanced order. Each product started a fresh server on a copy of the same fixture and reused one HTTP connection for its first request, three warmups and 64 repeated requests. The run accounted for all 1,800 servers, 3,600 phases, 117,000 timed requests and 5,400 warmups. [Query definitions](../public.py) · [Five-arm driver](../public_link.py)

The Rust checkout was `76e33a06a85d4e5108a59f2aac92070df70e51de`. The policy and runtime were built from Vive `6ca5741a530398ca8a9eb0b1668fdb07a8c63f29`. The five-arm driver was pinned to `53b3047f09ba1d11bfc4a169827b2c5996ace629`. Ordinary scalar compiles the Vive policy to scalar Rust. Ordinary native calls checked native C and can fall back to Rust. Plugin scalar and plugin native use the same linker-plugin settings as plugin bitcode, which supplies the C policy as LLVM bitcode. The study retained generated sources, downstream compiler/linker commands, release binaries and observed execution paths. It did not independently establish the original `nativeC` and `nativeRust` frontend executable build identities. [Build and node details](../link-results/README.md)

The native C policy bodies matched between the ordinary and plugin-native products. The Rust workers used indirect calls in the first and direct calls in the second. The bitcode product inlined the policies and changed code beyond the call sites. For one offset-page request the limit policy saw `[1, 64, 2048, 0, 0]`. In one backward-cursor request the cursor policy saw `[0, 0, 0, 0]`. The inlined limit decision merges success and fallback. The observations identify selected execution paths. They do not measure a call count or an isolated foreign-call cost. The cursor retained Rust's `VecDeque<Doc>`. [Cursor diagnostic](../seek.py)

## Checks and timing

Before timing, all five normal binaries matched 60 complete query results, 20 token checks and 120 explain responses. A separate diagnostic verified 30 cursor-constructor decisions. During measurement, the driver checked all timed responses against the frozen expected objects and recorded the exact-checked counts. It retained the validation bodies and per-request timing records. It did not retain timed response bodies for a second semantic replay.

The primary metric covers a complete first request or repeated HTTP batch divided by the completed request count. Store copying, server startup, warmups, checking the bodies after the batch, and shutdown were outside that interval. Server CPU time came from a 100 Hz counter. Of the 1,800 first phases, 516 recorded zero ticks, as did two repeated phases. The tables leave ratios with zero denominator unavailable.

The run finished with exit zero on October 26, 2026, from 21:11:00.969078 to 21:41:54.906215 UTC. The server used CPUs 64 and 70 and the client used CPU 72. Other work ran on the shared host, including two recorded compiler campaigns on CPU 68. The OS caches were warm or uncontrolled. Synchronous mirroring added I/O between observations. The first offline analysis found 60 missing validation files in the mirror. The original validation tree was intact. After its 90 files were copied unchanged, the same analyzer accepted every observation. The repaired mirror matched all 5,499 original files and 48,875,941 bytes. Independent review reconciled the 1,440 absolute and 1,728 paired table rows. [Analysis method](../analysis.py)

The earlier complete-node experiment found that bitcode removed part of the cost of the opaque native boundary. This full-query cohort measures the effect after document reads, pagination, serialization and HTTP are included. It gives the port a reason to test a larger operation per native call, such as sorting a batch of order descriptors while Rust retains document ownership and async polling.
