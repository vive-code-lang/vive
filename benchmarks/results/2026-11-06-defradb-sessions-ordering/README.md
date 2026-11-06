# DefraDB session and ordering runtime

On the Xeon, moving PATCH into the checked service process reduced the median durable request from 350.4 to 275.7 µs. Reusing private snapshot storage reduced copied-order decision time on both machines. Binding index fields improved repeated comparisons. The complete Rust query planner saw smaller, mixed changes.

## Durable PATCH on Xeon Platinum 8573C

| Request | Process-backed Vive | In-process Vive | C++ HTTP with SQLite WAL, FULL |
|---|---:|---:|---:|
| One document, alternating integer updates | 350.4 µs | 275.7 µs | 288.4 µs |
| Two documents, alternating two-field updates | 530.0 µs | 481.0 µs | |

Each run used 64 sequential localhost PATCH requests, one durable acknowledgement each. The table reports the median of 12 trial medians for the first row and eight for the second. Arm order changed in each block. In separate instrumented runs both the new service and SQLite made 64 data-sync calls for 64 updates. Both Vive services recovered the last acknowledged values after SIGKILL and produced the same durable files, including the 98,918-byte document store in the two-document case. Eight HTTP rejection and success controls produced identical status codes and response bodies. SQLite implements the one-document update with a different storage engine. The standalone journal was unchanged.

## Copied ordering on Apple M5 Max and Xeon

Median nanoseconds per decision over 20 samples of 200,000 calls. Every arm copies the complete input before deciding. The reused arms keep storage between calls and still execute the copy. C++ and Rust call from the same harness as Vive. The Go control uses its own executable and timer. Results include successful and refused ordering decisions.

| CPU | Fields | Vive fresh | Vive reused | C++ reused | Rust reused | Go reused |
|---|---:|---:|---:|---:|---:|---:|
| M5 Max | 2 | 19.83 | 4.19 | 4.12 | 4.88 | 3.74 |
| M5 Max | 3 | 21.08 | 4.49 | 4.87 | 5.60 | 4.59 |
| M5 Max | 16 | 29.59 | 11.82 | 15.86 | 16.71 | 16.44 |
| M5 Max | 64 | 56.42 | 46.59 | 58.92 | 62.30 | 58.52 |
| Xeon | 2 | 16.38 | 10.59 | 10.53 | 10.54 | 8.95 |
| Xeon | 3 | 16.84 | 10.98 | 10.52 | 11.12 | 11.25 |
| Xeon | 16 | 29.34 | 21.56 | 27.37 | 27.92 | 31.42 |
| Xeon | 64 | 84.56 | 66.47 | 107.35 | 107.45 | 110.63 |

## Borrowed ordering and complete query plans

Median nanoseconds per 16-field borrowed decision over 12 samples of 70,000 calls. The raw column uses ordinary generated Rust string equality. A schema with bounded names can select the short-text implementation. Preparing numeric keys removes string comparison from the decision. The last column charges the query for resolving all its field names before a single key comparison.

| CPU | Shape | Raw text | Short text | Keys ready | Bind and compare |
|---|---|---:|---:|---:|---:|
| M5 Max | forward | 38.97 | 16.43 | 5.08 | 159.16 |
| M5 Max | mixed-direction | 25.22 | 9.57 | 2.40 | 163.18 |
| Xeon | forward | 49.63 | 32.72 | 8.77 | 294.25 |
| Xeon | mixed-direction | 28.37 | 16.16 | 4.67 | 295.83 |

The planner compares borrowed names on first use. Reusing an immutable schema prepares its stored indexes once. When a single length-admissible candidate remains in its first-field bucket, the planner can compare the remaining names directly. The ordering tests also cover long names, non-ASCII text and embedded NULs. Both public planning entry points use the installed port.

Complete Xeon planning times below include the rest of `Planner::plan_with_index_info`. Cold calls construct a fresh planner and clone its collection. Warm calls reuse a planner. Each of 16 alternating blocks issues 1,000 calls per arm and checks the selected index. Candidate indexes share the first ordering fields and can differ only on the last field's direction.

| Fields | Indexes | First matching index | Cold before → after, µs | Warm before → after, µs |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 1.99 → 2.08 | 1.30 → 1.31 |
| 16 | 1 | 1 | 13.05 → 13.14 | 9.69 → 9.61 |
| 16 | 4 | 4 | 17.60 → 17.71 | 11.12 → 10.64 |
| 16 | 32 | 1 | 48.54 → 49.08 | 27.66 → 28.27 |
| 16 | 32 | 32 | 47.06 → 45.98 | 29.67 → 29.07 |

Building the dictionary on first use added about 8–10 µs to a cold 32-index plan in the initial trial. Deferring preparation removed that penalty. On the final maintained clock, the smallest cold plan still cost about 0.10 µs more. Faster helpers did not produce a consistent whole-planner speedup.

## Replay

Run the `workspace-ordering`, `direct-host` and `ordering-plans` studies as described in the [study guide](../../studies/defradb/README.md). Use `python3 scripts/artifacts.py restore defradb-sessions-ordering` for individual samples and the HTTP replay. The runs used the [checked compiler and port](https://github.com/vive-code-lang/vive/commit/ab475fd596d40c9e5b9fe0551f4244be7739d19f) and [pinned DefraDB Rust source](https://github.com/sourcenetwork/defradb.rs/commit/76e33a06a85d4e5108a59f2aac92070df70e51de).

The 19 archived files were restored and compared with the original captures. The archived HTTP scripts also passed against the service built entirely on Linux.

For HTTP replay on Linux, build both service revisions. Set `VIVE_OLD_CLIENT`, `VIVE_OLD_SERVER`, `VIVE_NEW_SERVER` and `SQLITE_SERVER` to the corresponding binaries. The archived C++ control links SQLite and uses Boost headers. Compile the archived `sync.c` as a shared interposer and set `SYNC_PROBE` to it. Set `VIVE_RESULTS` to a fresh output directory. With `benchmarks/studies/defradb` on `PYTHONPATH`, run `raw/http-clock.py` followed by `raw/two-document-clock.py`. For the Go control, build `raw/go-workspace.go` and pass the executable and an output JSON path to `raw/go-snapshot.py`.
