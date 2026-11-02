# PostgreSQL grouped HAVING

The loopback study seeds ten documents in four groups, restarts each real DefraDB server, and checks the persisted document IDs and six SQL results. It times `psycopg2` from `cursor.execute` through `fetchall`. The default runs 72 measured requests, covering an ordinary count predicate and an aggregate predicate over a 4,102-byte field name. The original clock runs 15 blocks and 24 calls for each of the six queries.

The grouped-response and splitter studies expose two parts of that request. The encoder calls the upstream private `encode_grouped_response` function on 32 documents, drains its data rows and checks the encoded byte count. Before timing, it compares the full PostgreSQL bytes of all 18 rows from the original eight-document correctness fixture. The splitter finds the first unparenthesized delimiter. Its timer rotates over the sixteen input addresses used in the original study. The default grades 512 independent strings. The full corpus grades 28,000 UTF-8, nested, unbalanced, empty-delimiter and embedded-NUL cases.

## Prepare and run

Use Linux, Rust 1.99.1, Clang and Clang++, and a Python environment with `psycopg2`. Set the two Core paths to built checkouts with `.lake/build/bin/nativeRust`. The public upstream archive is downloaded on first use. For an offline build, pass `--rust-archive FILE --cargo-home DIR --offline` with a populated Cargo cache.

```bash
study=benchmarks/studies/defradb/service_history/postgres
cores=(--before-core /path/to/b5df8260c/core --after-core /path/to/c6014b6e7/core)
python3 "$study/prepare.py" "${cores[@]}"
python3 "$study/prepare_components.py" encoder "${cores[@]}"
python3 "$study/prepare_components.py" splitter "${cores[@]}" --diagnose

./benchmarks/bench study defradb-postgres-having-loopback -- --python-env /path/to/venv
./benchmarks/bench study defradb-postgres-grouped-response
./benchmarks/bench study defradb-postgres-having-splitter
```

Set `VIVE_BENCH_POSTGRES_ENV` to reuse the same Python environment for subsequent loopback runs.

`stock` is the public Rust implementation. `before` and `after` compile the retained `having_split` Core procedure using the suite's frozen issuers. `previous` and `selected` compile the original retained Rust exports from the historical study. The same upstream handler invokes all four checked variants. The splitter also includes a Clang++ control that follows the upstream parenthesis and delimiter rules. [Source and original clocks](history.json) [Component inputs and original output counts](component_history.json)

Use `--cohort historical --original` to repeat each original clock or `--cohort all --original` to measure the frozen issuers alongside it. The encoder uses 17 blocks, six cases, 120 ordinary responses per sample and 20 responses for the long identifier. The splitter uses 13 blocks and 26 shapes, with both generic and host-native code. Add `--out FILE` to the component studies to save the raw paired observations.

## Diagnose a gap

The following commands keep the service, encoder and scanner measurements separate. Use a new artifacts directory to retain the server logs, stores and SQL receipt.

```bash
./benchmarks/bench study defradb-postgres-having-loopback -- --query long --cohort all --original --artifacts /tmp/vive-having-run
./benchmarks/bench study defradb-postgres-grouped-response -- --case long --cohort all --original
./benchmarks/bench study defradb-postgres-having-splitter -- --original --target native --case nested-hit/4096 --arm after --arm selected --arm after-selected-scan --arm selected-after-scan
```

The last command crosses the complete generated private `next_event` worker while preserving the other functions in each Rust unit. `after-previous-scan` restores the earlier word-comparison implementation. The `after-before-equality` and `after-before-entry` controls separately restore the frozen pre-unification equality worker or public entry. Their reverse controls are available too. Every selected control goes through the same independent string corpus before timing. The prepared Rust modules and native shared libraries are under the setup cache's `splitter` directory for source or object inspection.

To measure the same worker exchange through the whole stack, prepare the encoder or server with `--arm after-selected-scan --arm selected-after-scan` and the same Core paths. Select those arms alongside `after` and `selected` in the corresponding study command.

For short scans, `python3 "$study/layouts.py" prepare` builds the two frozen programs at eight matched ELF addresses. `python3 "$study/layouts.py" run --rounds 13 --out /tmp/vive-having-layouts.json` grades and times those placements. [Xeon results](RESULTS.md)

The original port revision was `b7c43d88f3398149ef0996b5976a4cd95a6f6354`. Its Core source, the two issued Rust units, the scoped upstream change, the original component timer and the protocol-row oracle are retained here. The live replay reads these files and the public Rust archive. [Port inputs](source) [Original protocol rows](encoder_rows.json)
