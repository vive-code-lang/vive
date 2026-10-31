# Native resource adapters

From `core/`, run `python3 bench/foreign/check.py`, optionally setting `CC`. The driver compiles Core clients to C, links them with Rust, and checks file, socket and thread effects on Linux and macOS. It probes live descriptors with POSIX `dup` and verifies that released descriptors fail with the same error as an invalid descriptor.

The cursor cases distinguish consuming and retaining close errors. The two-job client exercises cancellation before selection, selection before cancellation and cancellation after completion. It also attempts two submissions with the same request key and handles failures while a sibling is still live. The socket case holds the peer open without bytes until join. Rust owns the worker and its descriptor, and Core owns the obligation to join. [Library](../../examples/resource/pending-read.vive) · [Client](../../examples/resource/read-jobs.vive) · [Worker and schedule controls](workers.rs)

## Returning a record from C

A private foreign procedure can return an ordinary, non-generic record of words that its module may construct. Declare the slot vacant at entry and live only on success. Use `nativeC export-many` and include the generated `<export>.providers.h` before defining the C provider. It declares the function and names every record field. The provider must initialize all fields before returning true. On false, Vive ignores the staged record and still publishes any separate words declared live on refusal. The [checked example](writebacks.vive) and its [C provider](writebacks.c) exercise both exits.

## Code size

The generated two-job client and the [hand-written C control](read-jobs-control.c) use the same three external functions, four-output address checks and output publication rules. Both passed the same ten host schedules under Clang and GCC. The table sums the machine text of the public entry and every local procedure in its object file on x86-64-v3. It excludes the shared Rust host, thread implementation and other ELF sections.

| Compiler | Option | Vive bytes | C bytes |
| --- | --- | ---: | ---: |
| Clang 18.1.3 | `-O3` | 540 | 400 |
| GCC 13.3.0 | `-O3` | 743 | 723 |
| Clang 18.1.3 | `-Os` | 554 | 401 |
| GCC 13.3.0 | `-Os` | 848 | 519 |

At `-O3`, Clang emits a 321-byte public entry and a 219-byte local helper for Vive. GCC inlines the entire entry. These are code-size measurements. Worker latency was not timed.

```sh
out=$(mktemp -d)
.lake/build/bin/nativeC export examples/resource/read-jobs.vive read_jobs vive_read_jobs \
  --trust-foreign-module examples/resource/pending-read.vive > "$out/jobs.c"
for cc in clang-18 gcc-13; do
  for opt in -O3 -Os; do
    for source in "$out/jobs.c" bench/foreign/read-jobs-control.c; do
      echo "$cc $opt $source"
      "$cc" -std=c11 "$opt" -march=x86-64-v3 -fPIC -ffunction-sections -Iruntime \
        -c "$source" -o "$out/entry.o"
      nm -S --size-sort --radix=d "$out/entry.o" | awk '$3 == "T" || $3 == "t" {print; bytes += $2} END {print "total", bytes}'
    done
  done
done
```

## Include several checked exports in a C caller

`nativeC export-local` writes one C include file. Its wrappers have internal linkage. Each file group shares one read and check among its listed procedures, which specialize in parallel. Give each group its own foreign module grants.

```sh
nativeC export-local pool.vive pool_get vive_pool_get \
  --trust-foreign-module pool.vive \
  --from bytes.vive buffer_copy vive_buffer_copy > checked.inc
```

Include `checked.inc` before the host's function declarations. This lets the C compiler inline across the caller and checked functions. Put all roots that will share this translation unit in the same invocation so Core can check duplicate wrapper names, provider prototypes and grant boundaries together. When the host has a canonical provider header, include it before `checked.inc` and pass `--host-prototypes` before the first source file. In the same prefix, repeat `--inline-root C_SYMBOL` for each private entry worker to receive the speed-build placement directive. Core checks each reachable provider against its expected C11 function-pointer type at compile time. Other host functions may be declared in the same header. Run `python3 bench/foreign/local_exports.py` from `core/` for a two-module example that exercises ordinary success and refusal.

Pass `--inline-root C_SYMBOL` before the first file to request inlining of one selected private worker into its checked wrapper. Repeat the option for additional symbols. GCC and Clang apply it in speed builds. Size and unoptimized builds retain ordinary inlining. A recursive root, a foreign root, and a worker with a separate loop placement policy also retain ordinary placement. The wrapper still checks its host arguments and publishes outputs only on success. [Caller counts and code sizes](../optimizer/export-placement/README.md)
