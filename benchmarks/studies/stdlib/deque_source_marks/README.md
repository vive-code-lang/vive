# Original deque instruction profiles

These programs reproduce 1,284 Linux x86-64 Callgrind measurements across eight direct retention implementations, two mutable-deque operations and two stages of contiguous rotation. The saved table and every fresh source-built program agree on the ordered result and the exact instruction count.

```sh
./benchmarks/bench study stdlib-deque-retain-direct-final
./benchmarks/bench study stdlib-deque-mut-paired-run-marks
./benchmarks/bench study stdlib-deque-mut-cursor-marks --full
./benchmarks/bench study stdlib-deque-contiguous-occupied-marks --full
./benchmarks/bench study stdlib-deque-contiguous-joined-marks --full
./benchmarks/bench study stdlib-deque-original-source-marks
```

Each source selector builds its original issuer and linked programs on first use. It requires the public Vive Git ancestry through `c6014b6e7`, Lean 4.19.0, Clang 18, Rust 1.88.0, Valgrind 3.22 and x86-64-v3 support. Use `--repo` for a separate public Git store and `--cache` for prepared programs. `--full` profiles every original row of the selected stage. `--jobs N` profiles independent children concurrently. The thirteen warm normal selectors took 0.51–1.58 seconds each on the qualification Xeon.

### Direct retention

Each source measures a ring of 4,096 or 65,536 words and a corresponding ring of owning elements. Six operations keep all, remove all, remove alternating elements, close the visit early, mutate an element or replace its owner. The Vive issuer identifies the checked predicate worker through the original Lean query. The original receiver outlines that worker in C and compares it with its matched Rust and Clang++ deque implementations.

For each language, Callgrind runs the complete operation and the predicate worker in separate processes. The complete mark includes deque construction, retention and the final ordered digest. The worker mark includes only the retention operation. All 576 whole-program call edges to the worker equal the independent worker counts. Before profiling, each source also passes 216 native control histories and 24 checked-reference histories, including empty, single-element and early-close inputs. The default uses all three languages and both marks for the 4,096-element alternating owning case. The full schedule uses 144 marks per source.

The last column is the predicate-worker count for 65,536 owning elements with alternating removal. The matched Clang++ control took 6,657,684 instructions and Rust took 7,602,124 in all eight stages.

| Study | Fixture | Issuer | Vive instructions |
|---|---|---|---:|
| `stdlib-deque-retain-direct-final` | `0051145a4` | `0051145a4` | 7,143,306 |
| `stdlib-deque-retain-direct-first` | `eb32f59e8` | `4dca083bd` | 8,912,768 |
| `stdlib-deque-retain-direct-physical` | `6924ea33f` | `4dca083bd` | 7,143,306 |
| `stdlib-deque-retain-aggregate-exchange` | `0d7b45dd6` | `cceb734c7` | 6,848,402 |
| `stdlib-deque-retain-c79-control` | `3599f68d6` | `5e8afc266` | 7,143,306 |
| `stdlib-deque-retain-sparse-exchange` | `0d7b45dd6` | `5e8afc266` | 7,208,838 |
| `stdlib-deque-retain-current-exchange` | `050e340f0` | `ef2f28a7a` | 6,848,402 |
| `stdlib-deque-retain-current-original` | `0051145a4` | `ef2f28a7a` | 7,143,306 |

### Mutable runs and contiguous rotation

The paired-run study at `2f96dc767` opens the two physical mutable runs, edits either every word or every seventeenth word, and closes them. The cursor study uses fixture `05b9d9cd7` with issuer `a2a2968bc`. It opens the full deque or an interior range and visits it forward, backward or from alternating ends. Each has six original geometries at 4,096 and 65,536 words and one Vive and one Rust mark per geometry. The counter starts after construction and stops before the ordered digest.

The contiguous stages at `8b5bdee5e` and `5072b2f8e` each measure seven ring layouts at capacities 256, 4,096 and 65,536. The checked and Rust clients bracket the actual storage operation and drain the complete deque after the counter stops. The earlier public `stdlib-deque-marked-contiguous` study includes a separate scalar treatment. Its selected and Rust counts match 28 of the 42 earlier-stage values and 35 of the 42 joined-stage values, including all fourteen 65,536-slot values in both stages.

The original Rust executables received names of 67 and 73 bytes. The normal rotation selector uses a relative link of the corresponding length. On each held and source-built executable this reproduced all 42 original marks. On the held earlier client, changing the name from 96 to 8 bytes raised the 4,096-slot high-shift Vive count from 21,858 to 21,950. Callgrind attributed the 92 additional instructions to `__memcpy_avx_unaligned_erms` (48), `__memset_avx2_unaligned_erms` (28) and `__memchr_avx2` (16). The matched Rust change was 48 instructions in `__memcpy_avx_unaligned_erms`. The checked C, its Clang object, the marker object and static archive matched byte-for-byte between the old and fresh clients. The complete Rust executables differ. Use `--program-name-bytes 8` or `--program-name-bytes 96` with `--full` to repeat the placement comparison.

### Source and evidence

The public recipe stages 5,143 paths across fifteen original revisions and nine original issuers. It resolves 751 distinct files from public Git witnesses, applies sixteen retained patches and supplies five complete historical files. All staged files matched the recovered Git inputs. The nine source-built issuers reproduced all 36 archived generated C units, including the outlined retention workers. An independent empty-cache build of the final direct-retain issuer passed its six normal marks and matched all four of its generated C units. The shared patch helper also restored all 5,143 paths in each of two fresh caches, one outside Git and one inside an ignored directory of the public checkout. The inside-cache client passed the same six marks, three predicate edges and four generated C comparisons.

The original data came from the Xatu stdlib reservation’s `direct-deque-retention-and-rust-unwinds`, `occupied-sparse-exchange-and-deque-cost`, `paired-deque-stock-replay`, `public-issuer-collections`, `occupied-rotation-and-owning-replay` and `public-3b8-combined-stdlib` packages. `original-traces.tar.gz` retains all 1,284 unmodified Callgrind files. `original.json.gz` associates each file with its input, actor, checked result and original count. The recorded selector reads the trace totals and call edges and independently computes the ordered digest. `source-built.json.gz` retains every full and bounded fresh row. `rotation-placement.json.gz` retains the ordinary-path, binding and executable-name trials and their complete observed counts. `qualification.json` records the source, checks and per-selector elapsed times.
