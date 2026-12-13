# Direct collection boundary

The [typed library](../typed/bag.vive) keeps vector storage private. Its
two mandatory resources use the same storage but have different terminal
operations. The [client](../typed/clients.vive) exercises an imported
vector and a FIFO queue. From the repository root, run

```sh
(cd core && lake build vive nativeC declarations collectionCases)
python3 -m unittest surface.tests.component.test_collection_instances
```

The [tests](../../component/test_collection_instances.py) compare 32
[vector histories](../vector/cases.json), eight queued pairs and four
[identity histories](holdouts.json) against their original expectations.
They also check that a foreign module cannot manufacture, inspect or
settle a different nominal owner with the same physical storage.

The [append client](../typed/pair.vive) edits two independently owned
vectors through the [batch module](../typed/batch.vive). The following
tests replay the ten original [allocation and sequence histories](../retained-pair/CASES.json)
in both formal orders. They also compare a re-export, a forwarding
function and a worker that reserves capacity and moves each element.

```sh
python3 -m unittest surface.tests.component.test_retained_collection_pair \
  surface.tests.component.test_retained_pair_forwarders
```

The original [pair](../retained-pair/QUALIFIED.md) and
[forwarding](../retained-forwarders/QUALIFIED.md) qualifications cover
draft provider syntax.

## Draft controls

The [draft component tests](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/component/test_collection_instances.py)
cover the earlier grammar, bound provider declarations and emitted frames.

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

Those initial probes establish a usable Core boundary, **not Surface mapping evidence**.
Allocation denial, relocation/drop history, distinct Surface resource identities
and full client behavior remain the next connector's independent gates. The
[protocol](PROTOCOL.md) retains them and the existing vector token loss. The
current 432-token client still exceeds direct Core even without its adapter.

```sh
python3 surface/tests/collections/direct/inspect.py \
  --lake /path/to/pinned/lake --core-tools-built-from BUILD_COMMIT \
  --artifacts /tmp/vive-direct-collections
```

## Surface qualification

Implementation `922dd85b` connects the [explicit private spelling](CANDIDATE.md)
to checked Core instances. At source `50d3a459`, using coherent Core tools built
from `08ebe9d5`, Clang and GCC each pass:

- 104 Reference and 312 native observations across inline/shared calls.
- All 32 original vector cases, including allocation refusal, forced relocation,
  exact requested bytes, values and disposal counts.
- FIFO deque, distinct same-storage resources and two private module holdouts.
- Ten located source refusals, six admitted wrong-code controls, and ten empty
  ASan/UBSan execution logs.

[Retained observations and command receipts](../../../../docs/spec/results/surface-collection-instances.json)
keep exact execution pins. `evidence.py` checks them against the frozen inputs,
including native output sentinels, with tests that reject changed observations,
lost allocation histories, false controls and missing sanitizer evidence.
Generated Core/C and binaries remain build artifacts.

This is a bounded private word-instance connector, not general Surface generics,
public owner transport, borrowing or a native-refinement proof. Deque holdouts
check values and final custody without fixing its allocation counts or exhausting
refusal paths. Core Fault and external-provider obligations retain their existing
limits. No source-token, whole-agent or deployment advantage is established.
The paired D43/C42 specification adds S-LIBRARY-002 on Core D42/C41.
The complete suite repeats at `31c73092`, with coherent tools at `0114c3b4`,
after the later compiled-query and Reference changes. The [current record](../../../../docs/spec/results/surface-collection-instances-current.json)
now records a further complete replay at `af558cd9`, with tools built from the
same revision after Core extended scalar capacity preservation. All observations
and controls agree with the earlier `a25425fb` and `31c73092` runs, whose retained
records remain in Git. It also preserves two failed source-consistency attempts: a concurrent
site-report refresh dirtied the checkout after execution. Committing that report
and repeating from a clean tree fixed provenance; no value oracle changed.

```sh
python3 surface/tests/collections/direct/replay.py \
  --lake /path/to/pinned/lake --cc clang --core-tools-built-from BUILD_COMMIT \
  --artifacts /tmp/vive-instances-clang --report /tmp/vive-instances-clang.json
python3 surface/tests/collections/direct/evidence.py \
  --check docs/spec/results/surface-collection-instances.json
```

## Source accounting

The [frozen counter](ACCOUNTING.md) ran after both handwritten Core controls
requalified at `da457d38`. Surface now needs **451 authored tokens**, including
its explicit bindings, versus **377/376** for the strongest Core control under
cl100k_base/o200k_base. Complete source closures are 2,121/2,123 versus
2,047/2,048. [Per-file counts and exact inputs](../../../../docs/spec/results/surface-collection-instance-counts.json)
retain both alternative Core controls and the explicit provider selection.

This removes 251 tokens from the earlier 702-token Surface-plus-adapter client,
but Surface still uses about 20% more authored tokens than direct Core here.
Neither minimum gate passes. Next investigate repeated outcome routing and
client contract overhead while retaining every value, failure and cleanup duty.
The first counter attempt stopped on a local `inspect.py` shadowing Python's
standard module; import isolation fixed the tool before any count was recorded.
