# Returning a shared reference

`-> item:&T@view` lends an item derived from `view` on success. Write `! item:&T@view` to lend it on refusal. The caller must keep the view alive through the last use of the result. A callee can project through intermediate read references, including across procedure calls. It can release those intermediate references before returning because the checker ties the result directly to the declared input. The native result is a pointer into the original storage. These operations allocate no memory.

`vector_get<T>` returns an element reference at a checked index. `heap_peek<T>` uses it to return the maximum from the private backing vector. An empty heap or an absent index leaves the result vacant. The fixture also forwards an element on an error exit, holds two references to the same element, and keeps an unrelated protocol obligation live during lookup. The caller releases the references before popping the heap.

The Lean ancestry check proves that an accepted source is the declared input or a descendant along live borrowing edges. The type checker rejects results derived from another input or a local owner, and rejects moving a collection or releasing its view while a result survives. The generated C and reference evaluator are checked against an independent value and allocation oracle. [Ancestry proof](../../Vive/Core/Loans.lean) · [Public client](project.vive)

## Follow the two references

After building the [Core tools](../../README.md#try-it), run the [client](project.vive) from the repository root with three elements, index one and mode zero.

<!-- vive:run -->
```sh
cd core
.lake/build/bin/nativeC reference bench/borrow-results/project.vive projections 3 1 0
```

```json
{"status":"ok","result":9976737249919}
```

Read the `inspect` function in the client. `vector_get` lends the first reference on success. `lookup_inverted` returns the second reference to the same element on its refusal exit. `using first` and `using second` keep both references live through the two `fold_pair` calls. The outer function then moves the vector into a heap, borrows the maximum and closes the loan before popping the owner. For a client with multiple possible backing inputs, follow the [origin checks](../borrow-origins/README.md).

From a built `core/` checkout, run `python3 bench/borrow-results/check.py --sanitize` for the [differential checks](check.py). Two cases try to drop the backing view before the last read of the returned item. The [last-use rule](../../spec/SPEC.md#vc-005) rejects this sequence whether the caller received the item on success or refusal. The harness checks native allocation and release histories and samples Reference results.
