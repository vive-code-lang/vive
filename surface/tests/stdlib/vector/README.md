# Word operations on a typed vector

The [client](typed.vive) uses [std.vector](../../../../core/std/vector.vive)
for element transfers and a shared index for `split_off`. Run the
independent histories from the repository root.

```sh
(cd core && lake build vive collectionCases declarations)
python3 -m unittest surface.tests.component.test_std_vector \
  surface.tests.component.test_std_vector_mutations \
  surface.tests.component.test_vector_capacity \
  surface.tests.component.test_vector_indexed_read \
  surface.tests.component.test_vector_replace
```

The [split cases](CASES.json) cover both ends, interior positions, denied
storage and a fault with both owners live. The [edit cases](../vector-edits/CASES.json)
record a bit for each successful check. The worker returns the complete
mask after observing the same contents, length, capacity and refusals.
The tests also replay [capacity](../vector-capacity/CASES.json),
[shrink](../vector-shrink/CASES.json), [shared reads](../vector-views/CASES.json),
[indexed reads](../vector-get/CASES.json), [replacement](../vector-replace/CASES.json)
and [insertion and removal](../vector-mutations/CASES.json). Copied words
survive a later edit. A denied insertion returns the offered element.

## Search and missing keys

The [search client](../../resources/resident-word-loans/history.vive)
compares an element-by-element read with `slice_find`, `slice_contains`
and `v.is_empty`. The three packets share [eight inputs](../vector-find/CASES.json).
The tests compare the first matching position, later pops and native
allocation events.

```sh
(cd core && lake build nativeC)
python3 -m unittest surface.tests.component.test_std_vector_find \
  surface.tests.component.test_std_vector_resident_find \
  surface.tests.component.test_std_vector_bool_queries
```

The [paired client](queries.vive) edits both owners after saving a
position and value. A separate control changes the caller's length
provider to refuse. Its [four results](../vector-bool-queries/refusal/CASES.json)
distinguish a failed observation from an empty vector or a missing key.

## Draft std.vector proposal


Source-only stdlib draft; no new compiler profile, target, prepare, build, tracked
edit, Git mutation or board/network action. Root validates every binding against
actual Core signatures before freezing this packet.

std/vector.vive is the proposed surface/std/vector.vive. It provides public opaque
Vector plus full-word Count/Value and singleton Done/Refused/Empty. Explicit word
bindings reuse actual core/std/vector_transfer.vive and its owned_vector import:
init, push, pop, release, reserve, reserve_exact, shrink_to, shrink_to_fit and
split_off. Private append_impl and strict public append reuse S-LIBRARY-022.
Scalar formal names cap/item/additional/minimum/at follow actual Core contracts.
There is no invented vector layout, generic binder, Source borrow profile or new
owner/native ABI. Public owner signatures remain Source-only native entries.

No len/capacity API is proposed: vector_len needs ref<Vector<T>>, outside the
current Source provider borrow connector. No arbitrary indexing/loans/iteration
or owned-element API is inferred. Shrinking is declared for Root's binding check;
it is not claimed runtime-tested by these ten split cases.

application.vive imports std.vector and exposes four scalar inputs plus a
four-word Report, fitting the existing collections/vector observer unchanged.
The application fills [1,2,3] up to bounded count, stops on first push refusal,
splits at a full-word index, drains both actual prefix/suffix to position-sensitive
base257 codes and settles suffix then vector. The selected raw guard runs while
both buffers contain their split contents and must publish no output words.
Ordinary split refusal drains/publishes the original unchanged prefix and no
suffix. Public library owner Results stay internal; only scalar Report exports.

Ten compact CASES rows are independently manual literals, authored before any
runtime: empty, full/end, start, middle, out-of-range, UINT64_MAX index, suffix
allocation refusal, growth before split, first-growth refusal and raw trap.
Word backing requests derive from capacities and existing geometric growth4:
[24,16] for3-element input split1; [32,16] for grow-from-zero then split1.
Denied allocation is external zero-based test input; contents and cleanup remain
separate from that control. The input-only physical observer asserts raw output
sentinels and reports allocations/releases/live0, not finalizer ordering or direct
backing-address preservation. Reference observes values/custody/attempt count.
Full-word Value/Count are declared; this cohort exercises UINT64_MAX as index,
not arbitrary full-word element roundtrips or allocator-size exhaustion.

The original observer is suitable because this application never invokes shrink;
its realloc observer intentionally asserts nondecreasing size. A future shrink
runtime suite must use an observer that correctly supports contraction, preserving
independent expected allocation/refusal semantics, rather than silently changing
this existing callback or claiming these cases qualify shrink.

Possible focused execution after Root checks/freeze: two call modes, one10-row
Reference batch each, native O0/O2 per mode, four native hosts total. That is20
Reference/40 native repeated observations, not20/40 independent histories. No
extra full/archive/benchmark campaign or size/performance/token/native-proof claim.

Static source/ASCII/JSON/sequence/request checks were performed; no compiler or
target was executed by this helper. Proposed commit:
feat(stdlib): add the checked word-vector library
