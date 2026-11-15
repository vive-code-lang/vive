# Native Core programs

Run commands in this guide from `core/`. For maintained performance comparisons, use the [benchmark suite](../../../benchmarks/README.md) from the repository root. Fixture-specific guides below retain their own qualification boundaries.

`nativeC` checks the same Core program as `vive check-exe` and emits C11 for Linux LP64 and Clang. Programs can use ordinary procedures, owned buffers, channels, publication and transaction settlement together. Run from `core/`.

```sh
lake build nativeC
.lake/build/bin/nativeC examples/service.vive > /tmp/vive-service.c
clang -std=c11 -O2 -pthread -DVIVE_OBSERVE=1 -Iruntime /tmp/vive-service.c runtime/runtime.c -o /tmp/vive-service
/tmp/vive-service --lost-ack
.lake/build/bin/nativeC reference examples/service.vive --lost-ack
CC=clang python3 bench/native/check.py
```

All linked procedures are checked. Only procedures reachable by calls, tails and forks from `main` are emitted, together with the native libraries required by those procedures and the host grants.

Each procedure receives a slice of ownership rows and a separate array of machine words. A call passes a prefix and preserves the caller’s suffix. A fork splits both arrays at the same index and joins both children. Self tail calls use a jump, and mutually recursive tails use Clang’s `musttail`. Finite closure dispatch lowers to word comparisons and direct calls. The native program carries no runtime type tag for an owner or protocol state.

## Calling a Core procedure from C or Rust

`nativeC export` emits a function with a C calling convention. For the [DefraDB ordering procedure](../defradb-ordering/ordering.vive), run from `core/`:

```sh
lake exe nativeC export bench/defradb-ordering/ordering.vive can_be_ordered_by_index vive_ordering > /tmp/ordering.c
clang -O2 -std=c11 -shared -fPIC -pthread -Iruntime /tmp/ordering.c runtime/runtime.c -o /tmp/ordering.so
```

```c
bool vive_ordering(const uint64_t *words, size_t word_count, uint64_t *result);
```

The caller provides a readable slice for the duration of the call and writable result storage. A zero-length slice may have a null data pointer. The wrapper allocates a private copy, so checked code can mutate, grow, or replace its owner. A successful call writes one result word. An allocation refusal or checked error returns false and leaves the output untouched.

This ABI admits procedures whose first slot is an owner and whose other input slots are vacant. Both exits return an owner in slot zero and a word in slot one. All other slots must be vacant. The wrapper releases the returned owner and clears saved scalars on either exit. Resource-library operations are available through the standalone host. The word-buffer export accepts reachable heap/word procedures with no external capabilities. As with standalone execution, a nonterminating client can run indefinitely, and failure to allocate host bookkeeping can end the process.

The [entry theorem](../../Vive/BufferExport.lean) starts with a represented private copy and proves heap accounting through the modeled release of the returned owner on either exit. Native pointer validity and translation to C are host responsibilities. The initial copy is part of the cost of every call.

## Resource libraries

| Import | Native host |
| --- | --- |
| `channel` | One capacity-one word FIFO. Blocking sends and receives park on a condition variable. Try operations and peer closure take checked return edges. The host records sent, received and discarded words. |
| `publication` | A writer releases a value and a reader acquires it before reading. The standalone host reads ticket zero and accepts seven publications, as in the three-bit reference instance. |
| `transaction` | An in-process adapter supplies transaction 17, delivery, acknowledgment and a definitive reconciliation answer. Its output counts applications and records the terminal receipt. |

The default native executable exits 0 on `ok` and 1 on `err`. It keeps one pending FIFO word and frees buffers without retaining release receipts. Build with `-DVIVE_OBSERVE=1` to retain execution histories and print JSON. Apply this flag to both the generated program and `runtime/runtime.c`. In this mode every checked return exits 0, and the JSON carries the language status.

The program’s entry declares its host grants. Observation output includes histories for each granted library, as well as return status, bank identity, allocations, releases, saved scalars and result words. With `--lost-ack`, the service reports one application and one finish receipt. With `--cancel`, cancellation before submission produces zero applications and one abort receipt. `--undelivered` exercises an unapplied submission and `--channel-io-error` forces transport refusal.

Unsigned word arithmetic wraps. An out-of-bounds load, store or copy takes the program’s error edge. Allocation and growth can fail on size overflow, allocator refusal, or an injected `--allocation-fails` or `--deny BANK EPOCH`. Scoped views check the extent once before the first access. The Lean theorem `static_cleanup_correct` validates the statically selected releases, and `NativeViews.schedules_refine` validates the serialized native order of disjoint scoped views.

The Lean theorem covers every finite execution of the modeled machine. The differential suite runs actual generated binaries against the reference interpreter and independent expected observations. Different native thread schedules can produce different outcomes in programs that use try operations. Underlying C, the allocator and pthreads are trusted. If a blocking fork cannot start a thread, the host exits with status 70. A pure heap fork can use its serial fallback. The host also needs enough stack and bookkeeping memory.

Linux x86-64, Clang 18.1.3, stripped dynamically linked executables:

| Program | Default ELF | Default `.text` | Observed ELF | Observed `.text` |
| --- | ---: | ---: | ---: | ---: |
| `chain.vive` | 14,608 B | 2,440 B | 14,640 B | 2,971 B |
| `service.vive` | 14,712 B | 2,912 B | 18,840 B | 3,883 B |

Compile the generated C with `clang -Os -std=c11 -pthread -s -Iruntime PROGRAM.c runtime/runtime.c -o PROGRAM` and inspect `.text` with `size -A PROGRAM`. For the observed build add `-DVIVE_OBSERVE=1`. In a separate FIFO run, 8,194 successful sends, 8,193 receives and one discarded word made zero direct runtime allocation calls in the default build. Thread-library allocations were outside that count.

[Ordinary throughput and binary measurements](../ordinary/RESULTS.md) · [Collection comparisons](../collections/RESULTS.md)
