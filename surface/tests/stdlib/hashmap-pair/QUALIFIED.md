# Map drain and iterator pairs

The [typed client](application.vive) compares the key and value of each yielded pair, including partial walks.
[Run the controls](../hashmap/README.md) with packet `hashmap-pair`.

## Draft qualification

The replay appends a test fragment to an isolated copy of the defining
`std.hashmap` module. The two private prototypes bind
`map_drain_next[word,word]` and `map_into_next[word,word]`. Each binding
retains its edit owner, returns two distinct word slots on success, and
returns the singleton `Empty` on exhaustion. The Source `Yield` outcome
carries the stored key and value.

## Independent expectations

Keys 8, 16 and 21 share home bucket 7 in the eight-bucket table, as
observed in the [entry placement probe](../hashmap-remove-entry/QUALIFIED.md#placement-correction-2026-11-23).
The insertion orders 16, 21, 8 and 21, 8, 16 fill slots 7, 0 and 1, with
different keys at each slot. The values paired with 8, 16 and 21 are
18446744073709551615, 0 and 9223372036854775815. Each observed pair sets a
distinct bit only after both words match. The client rejects duplicate
bits, so a final mask of 7 certifies all three pairs in either traversal.

The full histories take three entries, observe `Empty` twice, verify zero
remaining entries and settle the owner. The drain returns the empty map
before releasing it. The early histories validate one pair and two
remaining entries before releasing their nonempty owner.

| Path | Report words |
| --- | --- |
| Full drain or into, either insertion order | `[0,3,0,7]` |
| Early drain or into release | `[0,1,2,1]` |
| Initial allocation refused | `[1,0,0,0]` |

Eight buckets with three words and one occupancy byte per bucket require
one 200-byte allocation attempt. Each successful history releases the
original block exactly once outside the resize callback. The denied
history makes no release calls. Every Reference row reports zero held
resources and no fault. Every native row exits with zero live blocks.

## Execution

The seven histories in [CASES.json](CASES.json) were frozen before execution
with SHA-256
`cab4fe99c5983ee868e8faa88b085d6dada59d56ea065d47eb371ff1aed431df`.
The first run used an importing application and was refused during
Source checking with `S_VISIBILITY` (command exit 2, runner exit 1).
The defining-module replay uses the same histories and the provider in
`40685ace7fbe9382ab3c4726e7d99f5160a2a243`. With Lean 4.19.0 and Clang
18.1.8 on Linux it passed all 25 child commands and exited 0. It checked
14 Reference and 42 native observations across inline and shared calls,
with native O0, O2 and O1 with ASan and UBSan.

```sh
python3 -B surface/tests/stdlib/check_hash_resources.py hashmap-pair \
  --lake /absolute/path/to/lake --cc clang-18 --output /tmp/hashmap-pair
```

The qualified evidence supports the flat outcome proposal in the
[pair transport design](../../../design/pair-yield-transport.md). Public
addition remains a joint Surface and Core decision.
