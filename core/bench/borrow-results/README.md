# Returning a shared reference

`item?:ref<T>@view` declares a reference result derived from the incoming `view`. The signature specifies which exits produce it. The caller must keep the view alive until the result is dropped. A callee can project through intermediate read references, including across procedure calls. It can release those intermediate references before returning because the checker ties the result directly to the declared input. The native result is a pointer into the original storage. These operations allocate no memory.

`vector_get<T>` returns an element reference at a checked index. `heap_peek<T>` uses it to return the maximum from the private backing vector. An empty heap or an absent index leaves the result vacant. The fixture also forwards an element on an error exit, holds two references to the same element, and keeps an unrelated protocol obligation live during lookup. The caller releases the references before popping the heap.

The Lean ancestry check proves that an accepted source is the declared input or a descendant along live borrowing edges. The type checker rejects results derived from another input or a local owner, and rejects moving a collection or releasing its view while a result survives. The generated C and reference evaluator are checked against an independent value and allocation oracle. [Ancestry proof](../../Vive/Values/Loans.lean) · [Public client](project.vive)

Run from `core/` after building the tools.

```sh
CC=clang python3 bench/borrow-results/check.py
CC=gcc python3 bench/borrow-results/check.py --sanitize
```
