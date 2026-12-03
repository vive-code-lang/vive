# Apply the result window after filtering

At Rust DefraDB `76e33a06a85d4e5108a59f2aac92070df70e51de`, an ordinary indexed query can consume its offset twice. The index scan takes the requested window of candidates, then the final `LimitNode` takes that window again from the visible rows. The scan can also stop before it reaches a row the caller has permission to read. Public `limit:0`, which means unlimited, can return just one indexed row.

The [correction](upstream.patch) requests all candidate keys from offset zero. Residual and permission filters determine which rows are visible, then the final `LimitNode` applies the offset and limit once. Cursor-specific bounds still come from the cursor planner. Evaluate this correction in a separate checkout. The [Vive port installer](../../port.py) and the frozen [query-policy comparison](../../bench/query_policy/README.md) use the original baseline for this operation.

## Reproduce the failure and test the correction

Start in the Vive repository root. Set `defradb_rs` to an absolute path to a Rust DefraDB repository containing the pinned commit. The commands extract a disposable copy without modifying that repository. Use Rust/Cargo 1.99.1 through Rustup’s `stable` toolchain, the upstream build dependencies and a Cargo cache populated for the pinned lockfile. The [test patch](tests.patch) adds a direct test dependency on the already resolved cursor package.

```sh
fix="$PWD/ports/defradb/fixes/indexed_window"
work=$(mktemp -d)
mkdir "$work/source"
pin=76e33a06a85d4e5108a59f2aac92070df70e51de
git -C "$defradb_rs" archive "$pin" > "$work/rust.tar"
tar -xf "$work/rust.tar" -C "$work/source"
git -C "$work/source" apply "$fix/tests.patch"
run_read_tests() (
  cd "$work/source" &&
    CARGO_TARGET_DIR="$work/target" cargo +stable test --locked --offline --release \
      -p db --test read -- --test-threads=1
)
run_read_tests
```

The original source should compile, then fail the new indexed-window and visibility tests. Inspect the failing assertions before proceeding. A dependency or compilation failure occurs before the regression is exercised. Apply the production patch to the same source tree and run the unchanged tests.

```sh
git -C "$work/source" apply "$fix/upstream.patch"
run_read_tests
```

## What the tests observe

| Test | Observation |
| --- | --- |
| `indexed_window_is_applied_once_after_candidates` | Checks unlimited, finite and exhausted windows, including a residual filter. The original source fails the unlimited-row assertion. |
| `visible_window_and_actual_cursor_seek_release_iterators` | Checks the permission-visible page, a keyed backward seek, the number of key reads and iterator release. The original source fails the visible-page assertion. |

The fixture uses Regolith, `QueryRunner` and `LocalDocumentACP`. The extended `CountingStore` records live iterators and seek results. At the pin, applying the one-file correction produced **70 passed, 0 failed, 1 ignored** in the complete read suite, including existing selectivity, pushdown, seek and mid-plan close/error cases. Several test names refer to earlier storage backends, but those cases exercised Regolith.

Prefix and range scans stream candidates, so the final node can stop pulling once it has enough visible rows. Exact, `IN` and `OR` scans can materialize extra candidates. The suite checks correctness and selected key reads. A latency comparison would need a separate measurement of those scan shapes.
