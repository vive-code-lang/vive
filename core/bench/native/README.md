# Native Core programs

The [native fixture](check.py) compares generated executables with the reference interpreter on the same inputs. It also compares their observations with independent expectations. Start in `core/` with the [pinned Lean toolchain](../../README.md#try-it), Python 3.11+ and Clang installed.

```sh
lake build vive nativeC
CC=clang python3 bench/native/check.py
```

The runner builds in a temporary directory. On success it exits 0 and reports the matching runs and rejected programs, followed by checks of thread creation, default-build exit status, allocation refusal under link-time optimization and a callable C export. The failure fixtures intercept allocation and thread creation using link-time wrappers on Linux and renamed calls on macOS. The other comparisons use the ordinary host.

## Inspect one transaction

The [service](../../examples/service.vive) submits a transaction and reconciles its outcome if the acknowledgment is lost. From `core/`, emit an observed worker and enable the same observation mode when compiling its runtime.

```sh
work=$(mktemp -d)
.lake/build/bin/nativeC --observe examples/service.vive > "$work/service.c"
clang -O2 -std=c11 -pthread -DVIVE_OBSERVE=1 -Iruntime \
  "$work/service.c" runtime/runtime.c -o "$work/service"
"$work/service" --lost-ack
.lake/build/bin/nativeC reference examples/service.vive --observe --lost-ack
```

Both JSON objects report `"status":"ok"`, `transaction.applied` equal to 1 and a single `finish` receipt for transaction 17. Compare the fields by name. With `--cancel` the service cancels before submission, so it records zero applications and an `abort` receipt. With `--undelivered` it reconciles an unapplied submission. The observed executable exits 0 on either checked return and reports the language outcome in `status`. The default executable exits 0 on `ok` and 1 on `err`.

## Calling a Core procedure from C or Rust

The [native manual](../../tools/native.md#calling-a-core-procedure-from-c-or-rust) gives the export command and caller contract. The [buffer export](export-buffer.vive) exercises caller-owned data at that boundary. Use the [batch export fixture](../multi-export/README.md) to check per-entry grants when emitting several C symbols.

## Resource libraries

| Import | Fixture behavior |
| --- | --- |
| `channel` | A one-word FIFO parks blocking senders and receivers on a condition variable. Its trace records sends, receives and discards. Try operations can take different return edges under different schedules. Use `--channel-io-error` to exercise transport refusal. |
| `publication` | The writer releases a value and the reader acquires it. The standalone host reads ticket zero and accepts seven publications, matching the three-bit reference fixture. |
| `transaction` | The in-process adapter supplies transaction 17, delivery, acknowledgment and a reconciliation answer. It records applications and the terminal receipt. |

The entry's grants determine which library histories appear in the JSON alongside bank IDs, allocations, releases, saved scalars and result words. Use `--allocation-fails` or `--deny BANK EPOCH` to exercise a heap refusal. A blocking fork that cannot create a thread exits with host status 70. A pure heap fork can fall back to serial execution.

The [Core model](../../DESIGN.md#implementation-boundary) covers static release selection and serialized scheduling of disjoint views. These fixtures exercise generated C with the host allocator and pthread implementation. For recorded Linux x86-64 executable sizes and allocation counts, see the [Clang 18 fixture report](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/native/README.md#resource-libraries). For a new throughput comparison, choose a workload from the [benchmark suite](../../../benchmarks/README.md).
