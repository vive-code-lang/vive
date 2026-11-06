# PostgreSQL HAVING through the C-backed Rust binding

This replay uses the original DefraDB workspace at `76e33a06a` on the Xeon Platinum 8573C. Core at `5f9fe9f3f` uses ordinary Clang 18.1.3 objects with a Rust 1.99.1 borrowing interface. The application retains its original release profile. Both seeds use the same 16 rotated input addresses, 32-document response encoder and real four-group loopback SQL workload. [Original study and workloads](../../studies/defradb/service_history/postgres/README.md)

Each cell gives the median for seed 6322 followed by seed 7112026. The frozen compiler is `c6014b6e7`. The historical 32-byte worker comes from `cb79dbbc`. The two exchanged-worker arms change only the private scanner in their respective historical Rust modules.

| Runtime | Unit | Frozen | Historical 32-byte | Frozen + historical scan | Historical + frozen scan | Current binding |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 4,096-byte nested scan | ns | 3340.35 / 3398.01 | 133.61 / 137.13 | 131.83 / 135.31 | 3270.80 / 3360.44 | 220.16 / 241.28 |
| 32-document response, long name | µs | 1347.03 / 1380.21 | 475.58 / 468.04 | 466.32 / 469.09 | 1361.55 / 1344.31 | 506.33 / 499.88 |
| Four-group SQL, long identifier | µs | 731.09 / 740.74 | 603.58 / 605.21 | 612.60 / 596.11 | 737.44 / 682.92 | 573.56 / 547.40 |
| Four-group SQL, ordinary count | µs | 326.95 / 330.97 | 329.03 / 309.25 | 325.59 / 302.60 | 317.88 / 334.82 | 318.59 / 341.41 |

Across the two seeds, the paired long-identifier SQL measurements took 22% and 24% less time than the frozen build. Each seed covered 10,800 timed SQL requests across five binaries and six queries. The 32-byte historical worker still had the fastest standalone scanner of the three unmodified builds. Ordinary count timings moved in opposite directions across seeds.

The separate short-input check placed the public function at each of eight verified offsets modulo 128. These ratios compare current time to frozen time. The denominator is the matched frozen entry at the same offset. The Rust wrapper calls the native Core worker through a separate function.

| Native short case | Median across offsets, two seeds | Range across offsets and seeds |
| --- | ---: | ---: |
| short/0 | 1.467 / 1.446 | 1.208–1.822 |
| nested-hit/3 | 2.169 / 2.172 | 1.991–2.420 |
| nested-spaces/3 | 1.308 / 1.238 | 1.076–1.457 |

Each splitter arm matched the 28,000-case oracle. The encoder matched all 18 expected wire rows from the eight-document fixture, and every server passed all six SQL answers after reopening the ten-document store. Allocations and compile time are outside these runtime measurements.

Restore the `core-postgres-having-replay` group for individual blocks, generated sources, disassembly, tool versions and the build/measurement drivers. The placement files use `before` for frozen and `after` for current. The ordinary timing files use `after` for frozen and `current` for current.
