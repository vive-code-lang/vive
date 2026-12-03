# Synchronous foreign writes

A trusted private `nounwind noescape` provider may borrow a `mutbytes` parameter to write into the caller's storage for one call. The argument must be live on both ordinary exits. Core passes the selected address and byte length as `uint8_t *, size_t`. A shared `bytes` parameter still becomes `const uint8_t *, size_t`.

A provider that writes a prefix before refusing changes those bytes in the caller. A scalar result published only on success keeps its caller-side value on refusal. Projections are checked before the foreign call, and a writable range must be disjoint from every other active argument. Empty ranges may use a null pointer. A trusted C provider must honor the extent, return without unwinding, and release access without retaining the pointer. The hosted reference evaluator requires a model for foreign code.

The [native fixture](native.c) observes the actual address passed for full and projected windows, changes bytes and returns both ordinary results. It checks caller-visible writes after refusal, overlapping host arguments, sibling subranges, untouched scalar outputs and out-of-range calls that must stay out of C. A second provider with the additional `threadsafe` promise writes disjoint views on joined workers. The checker rejects this call if either promise is removed. The [source](writes.vive) declares the two providers.

From `core/` with the [compiler built](../../../README.md#try-it), run the optimized caller with Clang. The second command exercises the same cases with GCC and its address and undefined-behavior sanitizer runtimes.

```sh
python3 bench/foreign/writable-view/check.py --cc clang
python3 bench/foreign/writable-view/check.py --cc gcc --sanitize
```

`Foreign.writable_view_admission` states the exact `noescape` and exit-occupancy conditions for a mutable byte formal. Bounds and separation use the same checks as an ordinary Core call. The theorem does not assign semantics to arbitrary C code.
