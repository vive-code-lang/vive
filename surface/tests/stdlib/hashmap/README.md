# Word map and set controls

The [typed insertion client](insert.vive) checks the original word offers,
duplicate flags, usable capacity and refusal cleanup. The [word-map
suite](../../component/test_std_hashmap.py) also covers replacement,
membership, clearing, resizing and removal. It checks every result word,
allocation attempt and held element against the independent histories.
It probes occupied indices 7, 0 and 1 to distinguish the current wrapped
chain from the older placement. A mandatory ticket can be offered through
`try_insert` but has no disposer for a discarded duplicate.

From the repository root, run

```sh
(cd core && lake build vive nativeC collectionCases)
python3 -m unittest surface.tests.component.test_std_hashmap
python3 surface/tests/stdlib/check_hash_resources.py hashmap-pair --output /tmp/hashmap-pairs --cc gcc
```

The second command runs the Reference histories. The third replays one
packet on Reference and native C at `-O0`, `-O2` and with AddressSanitizer and
UndefinedBehaviorSanitizer. It checks the size and order of allocation and
release requests. Choose a fresh output directory for each packet.

| Packet | Histories |
| --- | --- |
| `hashmap` | 5 offers and refusals |
| [`hashmap-drain`](../hashmap-drain/application.vive) | 3 drains |
| [`hashmap-into`](../hashmap-into/application.vive) | 3 consuming iterators |
| [`hashmap-pair`](../hashmap-pair/application.vive) | 7 pair walks |
| [`hashset`](../hashset/application.vive) | 5 set histories and 5 denied allocations |

The [map guide](../../../../core/std/map.md) explains the typed operations.
The original candidate, source and controls below belong to the draft
qualification.

## Draft facade controls

The planned Source facade binds Core word/word map initialization, length,
usable capacity, insertion and release. Insertion reports 1 for a new key and
0 for replacement. Refusal preserves the map and Source scalar arguments.
The actor checks those flags, length, usable capacity, unchanged caller values,
and allocation/refusal cleanup through five independent fixed histories.

[CASES.json](CASES.json) fixes outputs and allocator/free/live observations before
implementation. [ALLOCATION-RULES.md](ALLOCATION-RULES.md) derives exact 200/400-byte
requests and NULL free events from maintained Core/runtime layouts. The original
Reference interpreter and native observer are unchanged.

Actual current Source rejects map insertion at the constrained-family binding.
The planned bridge must use Core's own word-property checker and preserve every
unrelated method, conditional, nominal and fault-disposal requirement across
both direct catalogs and declaration JSON. These controls grant no permission
by themselves. No lookup payload, collision, iterator, generic nominal key,
performance or native proof is claimed.
