# Numeric input references for resident word queries

## Borrow an entry by a word key

In [the typed example](lookup.vive), `resident` accepts the key first and
returns `&word@map`. The call to `std.map.get` borrows the key only for
the lookup. The returned reference borrows the map. `read` copies the
referenced word so the caller can insert again.

Run the [component tests](../../component/test_scalar_reference_residents.py)
from the repository root after building the test tools.

```sh
lake -d core build vive nativeC collectionCases
python3 -m unittest surface.tests.component.test_scalar_reference_residents
```

Reference and generated C replay the [five existing histories](CASES.json),
including allocation refusal when opening the map or inserting its first
entry. The native observer also compares requests, frees and live blocks.
The tests reuse both Core lifetime controls below with a `std.map` import.
The [offer control](../../stdlib/hashmap/insert.vive) runs the same inputs
without the lookups in the [map tests](../../component/test_std_hashmap.py).

## Historical provider adapter

The candidate maps one explicit numeric value parameter to a retained readonly
Core ref<word> query. It copies the Source value into a temporary word home and
opens a call-scoped reference. Both ordinary Core exits close the query reference
and then its word home before either Source match arm runs. The produced word
resident borrows only the original owner, independently of the query snapshot.

The control retains the qualified five-operation word-map module and caller.
The candidate adds copied get, empty/missing/MAX and duplicate-value checks while
retaining the original reports. Five exact original case objects are reused;
these internal lookup assertions do not create a new input/output corpus.

The corrected Core control admits closing query and key_home before reading the
still-live owner-borrowed result. Its negative swaps only those drops and must
refuse dropping key_home while query remains live. Initial malformed-header
controls remain separate historical baseline receipts.

The planned Source mapping requires genuine exact origins and one explicit
numeric value parameter. Extra references, Bool, writable/borrowed inputs,
nonparent result origins, arbitrary helpers and escaping query references are
excluded. No caller syntax or Core/native ABI change is introduced. Core-provider
hard faults remain within the existing trusted boundary; this is not a body
purity or general exceptional-cleanup theorem.
