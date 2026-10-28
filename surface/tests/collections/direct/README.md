# Direct collection boundary

The checked Core interface can describe both relevant collection shapes:

| Library | Checked owner type | Inserted item on success/refusal |
| --- | --- | --- |
| `owned_vector` | `buffer<T>`; the alias has no nominal declaration | consumed / retained |
| `owned_deque` | opaque `Deque<T>` | consumed / retained |

Both explicit `drop` procedures consume their sole owner on both ordinary exits.
`vector_release_empty` retains it on refusal and cannot substitute for that
terminal policy. The query also exposes ordering constraints and borrowed results;
those facts must remain explicit exclusions from a first ordinary binding.
An opaque `DequeIter<T>` is anchored, so opacity alone does not establish eligibility.

Two direct Core probes instantiate the actual libraries at `word`, acquire a
collection, insert a copy, remove it and finalize the collection. At `adc29464`,
8 Reference and 32 native observations pass under Clang/GCC O2 and ASan+UBSan,
including zero capacity and the maximum transported word. Four independently
constructed callers reject for an exact collection-type mismatch or access to
a private procedure. The probe repeats unchanged at `ec535fc6` after the public
deque truncation/search additions, using coherent tools at that revision.

[Retained interfaces and observations](../../../../docs/spec/results/surface-direct-collections.json)
include the original failed attempts: an incorrectly absolute import, a type
diagnostic matcher expecting the word `type`, and a provenance preflight stopped
by the changed Core spec. The final controls preserve relative imports and require
the actual expected/found types. No positive value oracle changed.

This establishes a usable Core boundary, **not an implemented Surface mapping**.
Allocation denial, relocation/drop history, distinct Surface resource identities
and full client behavior remain the next connector's independent gates. The
[protocol](PROTOCOL.md) retains them and the existing vector token loss. The
current 432-token client still exceeds direct Core even without its adapter.

```sh
python3 surface/tests/collections/direct/inspect.py \
  --lake /path/to/pinned/lake --core-tools-built-from BUILD_COMMIT \
  --artifacts /tmp/vive-direct-collections
```
