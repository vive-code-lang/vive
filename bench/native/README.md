# Ordinary procedure lowering

`nativeC` reads System source, resolves names, infers block types, checks the core program, and checks that both exits from `main` discharge every owner. It emits C11 for Linux LP64 and Clang. Run these commands from the project root.

```sh
lake build nativeC
.lake/build/bin/nativeC examples/chain.co > /tmp/colang-chain.c
clang -O2 -std=c11 -pthread -Ibench/native /tmp/colang-chain.c bench/native/runtime.c -o /tmp/colang-chain
/tmp/colang-chain
.lake/build/bin/nativeC reference examples/chain.co
CC=clang python bench/native/check.py
```

Each procedure becomes a C function over a contiguous slice of rows. Direct calls pass a prefix and preserve the caller's suffix. Self tails use a jump, and mutually recursive tails use Clang's `musttail`. The frontend lowers a finite closure's tag and environment to word comparisons and direct calls. Both fork children run, and the parent resumes after they join. A refused pthread start runs the two bank slices sequentially.

Unsigned 64-bit arithmetic wraps. Loads and stores take the program's error edge on an out-of-bounds index. Buffer allocation can take the same edge on size overflow, epoch exhaustion, native allocation failure, or a requested test refusal. Block types select which rows to release during cleanup. The Lean theorem `static_cleanup_correct` checks that release plan against the raw machine.

A scoped view checks its required extent against the actual owner once before any effects. Its finite body emits ordinary accesses at constant offsets, serializing sibling view operations in source order. The checker rejects conflicting child loans during compilation. The theorem `NativeViews.schedules_refine` proves that every admitted interleaving gives the same final word at each offset as this order. An extent that exceeds the owner's length takes the view's error edge with the buffer intact.

Both executables print the return status and each physical row's bank, word, issued count, actual release receipts, and saved scalars. Pass `--branch-false` to select the second external branch, `--allocation-fails` to refuse every buffer allocation, or `--deny BANK EPOCH` to refuse a particular acquisition. The reference runs the raw System step function with a 100,000-step budget and selects the same LP64 refusal edge for unrepresentable allocations. The C runtime retains the observation ledger until the result has been printed. A dependent table walk measures throughput, application instruction bytes and linked size for this backend. [Matched C++ and Rust results](../ordinary/RESULTS.md)

The execution assumes adequate C stack for ordinary recursive calls and storage for the saved-scalar and receipt lists. The runtime exits with status 70 if it cannot allocate that bookkeeping or establish a child join. C rendering, the C compiler, and the allocator and pthread ABI remain trusted. A linked library dialect receives an explicit diagnostic at the native entry point.
