# Record scans and joined workers

Four native entries measure record validation through the public C ABI. Each call rotates among the same 32 pointer, starting-offset and visible-length combinations as the original timer. The driver independently walks the input before timing. It checks the complete output, including the field or cursor published after a partial read and the refusal of an overlapping output pointer.

| Entry | Result | Original timed inputs |
| --- | --- | --- |
| `complete_links` | A nonempty sequence of complete 12-byte DefraDB links | 0, 1, 16, 64, 256, 1,024 or 8,192 links, complete or truncated |
| `last_field` | 1 on completion, otherwise the last successful field | 1, 16, 256 or 4,096 six-byte records, each with four tails |
| `last_record` | The last successful field on either exit, initially 177 | The same counts and tails |
| `root_partial` | 1 on completion, the cursor on a short first field, or the first field on a short second field | The same counts and tails |

The six-byte rows contain a big-endian 16-bit field followed by a little-endian 32-bit field. A complete record, a one-byte tail, a four-byte tail and an early cutoff after two bytes exercise different exits. The public byte-equality fixture supplies the original `last_field`, `last_record` and linked `published_rows` procedures. The separately archived `root_partial` and DefraDB link programs are retained here. The native controls use the original Rust and C++ implementations, including public pointer and overlap checks. [Checked Core fixture](../../../../../core/bench/optimizer/byte-equality/cases.vive) · [Separate partial-record source](source/root_partial.vive) · [DefraDB link source](source/vector_records.vive)

```bash
./benchmarks/bench run core-record-last-field-4096-short-second \
    core-record-last-record-4096-fit core-record-root-partial-16-short-first \
    core-record-links-64-fit --quick --before "$BEFORE" --after "$AFTER"
```

## Prepare the focused observers

Set `BEFORE` to a built checkout of `b5df8260c` and `AFTER` to a built checkout of `c6014b6e7`. Both need `core/.lake/build/bin/nativeC`. Clang, Clang++ and rustc build the host's actual programs. Preparation is outside all clocks.

```bash
study=benchmarks/studies/core/scoped_history/records
python3 "$study/prepare.py" joined leaf rust frames \
    --before-core "$BEFORE/core" --after-core "$AFTER/core"
./benchmarks/bench study core-joined-record-parents
./benchmarks/bench study core-record-native-fitted
./benchmarks/bench study core-record-rust-thresholds
./benchmarks/bench study core-record-linked-worker-frames
./benchmarks/bench study core-record-export-footprint
```

The joined parent study measures a scan before a join, after a join, on both sides, and on an independent dispatch branch. Each parent publishes status, cursor, field, left-worker value and right-worker value. A successful dispatch creates a pthread, runs the other worker on the caller and joins the launched thread. An injected failure returns through the actual failed-create edge. The bypass makes zero launch attempts. The five historical arms use the prior and selected issued C, the selected parent with inlining disabled, Rust and C++. All five keep the same checked public wrapper and cancellation boundary. The default also measures the two frozen Core issuers. [Joined programs](source/joined_parents.vive) · [Hand pthread adapter](joined/join.c)

The fitted-row observer has four historical C cohorts. `initial` adds terminal-row substitution, `small` tests the short-input threshold, `row` compares a threshold and a row clone, and `fitted` compares direct final-row loads to the predecessor and candidate. `frozen` measures the two unification issuers. `tails` crosses their shared issued worker with direct handling of an input shorter than one row or a fully fitted range. Each retained C file is the actual historical unit. Identical units across compiler phases share one file. The borrowed Rust observer separately measures the two original `small` and `room` threshold candidates with its original Rust and C++ controls. [C phase inputs](issued/leaf/roles.json) · [Borrowed Rust phase inputs](issued/rust/roles.json) · [Tail interventions](controls.py)

For a real pthread on Linux, select two CPUs on separate physical cores. The driver uses both for dispatch and the first for bypass or injected failure. Its timer runs inside the child process. To inspect one matched cohort and save its raw block order, run the following commands.

```bash
./benchmarks/bench study core-joined-record-parents -- --historical --original \
    --case two_loops/65536/fit/fork --cpu 12,14 --out /tmp/joined.json
./benchmarks/bench study core-record-native-fitted -- --profile tails --original \
    --case last_field/4096/early/native --out /tmp/tails.json
./benchmarks/bench study core-record-rust-thresholds -- --profile room --original \
    --case last_record/1/fit/native --out /tmp/rust-rows.json
```

The scalar-pair observer runs the **same two workers** in both modes. It compares two ordinary checked calls with one checked `parallel` and a real pthread join. Each worker advances a distinct scalar CRC32 state over a caller-selected number of zero octets. The indexed step comes from Core’s portable IEEE CRC32 library. No input buffer is read. The host grades both published words and a digest of every timed result against Python’s zlib. An untimed instrumented client counts successful creates, physical child starts and matching joins. A separate serial pass measures one active worker with its sibling empty.

```sh
study=benchmarks/studies/core/scoped_history/records/joined
python3 "$study/scalar.py" --blocks 21 --seed 20261115 --output /tmp/scalar.json
python3 "$study/scalar.py" --read /tmp/scalar.json
```

Build `nativeC` in `core/` first, or pass its path with `--native`. To reproduce a Linux two-core window, prefix the time-producing command with `taskset -c CPU_A,CPU_B` using two physical cores. The timed executable calls native pthread functions directly. The public serial and parallel ABIs both accept the two count/seed pairs and publish both CRC states. [Checked pair](joined/scalar.vive) · [Native observer](joined/scalar_time.c)

The complete differential study grades 51,000 checked-machine frames across 34 source programs, including 979 ABI refusals. A linked worker either swaps two live caller words or updates them while reading fields. A separate caller observes the success/refusal edge and adjusts its returned word. The joined-worker grade exercises 640 real launch attempts, including 50 failures. It checks both workers' last successful field and offset, all four normal outcome combinations and both borrowed inputs. Use `--original` for all the frames, and `--out FILE` to save the result. [Original source and frame corpus](source/reference_states.tar.xz) · [Linked worker](source/worker.vive) · [Joined workers](source/joined_workers.vive)

The export observer measures fresh compiler processes, emitted C bytes and native object text for the real link validator, its field decoder and synthetic 8-, 32- and 96-field rows. Supply `--cc clang --cc gcc` on Linux to measure both downstream compilers. An optional original issuer pair can be supplied with `--historical-before` and `--historical-after`. Historical timing summaries are retained separately from fresh runs. [Original results](original-results.json.gz)

## Registered DefraDB callbacks

The service-component study calls the real Rust76 `DefraMergeOperator` membership, partial fold and full merge. The original installed vector source validates an entire sequence of links and then decodes individual fields. The `c-both` arm crosses the C ABI for each field as well as for validation. The public setup installs those exact vector modules in the pinned storage crate, then builds its five original example programs. The original full releases also had other storage integrations. Their archived binaries can be passed to `--products` to measure those full builds.

```bash
python3 "$study/callbacks/prepare.py" issue --before-core "$BEFORE/core" --after-core "$AFTER/core"
python3 "$study/callbacks/prepare.py" build
./benchmarks/bench study core-record-regolith-callbacks
./benchmarks/bench study core-record-regolith-callbacks -- --original \
    --arm stock --arm c-extent --arm c-both --arm before --arm after --arm after-fields \
    --case full/1024/0 --out /tmp/record-callbacks.json
```

The default builds stock Rust, the checked borrowed Rust, the original C validator candidates and per-field crossing, the hand validator, both frozen checked validators, a frozen post per-field crossing and a C++ validator. `--arm ROLE` limits preparation and execution. `--measure-only` builds the clock client alone. The full grade uses all five programs and compares 1,437 callback results, 8,192 deep merges and 2,048 tall merges byte-for-byte with their original stock outputs. It also checks both marked allocation observers. [Pinned upstream source](../../../defradb/service_history/upstream.py) · [Upstream license](../../../defradb/service_history/UPSTREAM-LICENSE.txt) · [Installed vector change](callbacks/vector.patch) · [Original callback clock](callbacks/vive_vectors_measure.rs)

The historical sources were `282bc11576` for native row replay and `915cc00887` for parent scans around a join. Their exact issued programs and hand controls are retained in this module. Fresh source preparation uses the retained files and the public Rust76 archive. [Original scope and medians](original-results.json.gz)

The [two-host comparison](RESULTS.md) includes the partial-row controls, real pthread and storage callbacks, export sizes and a [compressed raw receipt](qualification.json.gz). On Linux, run `./benchmarks/bench study core-record-scan-instructions -- --profile remainders --case root_partial/4096/short-second` to count work inside the public procedure.
