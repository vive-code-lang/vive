# Shared ordered iterator histories

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation). Run `lake env python3 bench/btree-iteration/check.py "$PWD" "$(mktemp -d)/btree-iteration"` for map traversal. Add `--projections` to exercise keys and values separately; the matching `profile.py` command measures whole lifecycles.

`map.vive` and `set.vive` insert the supplied keys, open an iterator, read a prefix, and try to clone its current position. Each later command selects an iterator and a direction. The caller records the key and value, presence and exact remaining length after each command. A refused clone continues from the original position. The Rust 1.88 control uses `BTreeMap<u64, u64>` and `BTreeSet<u64>` and their stock double-ended iterators.

On source `7dc2c9fd` and the normal `4cbcf61b` compiler, 5,466 ordinary histories and 645 forced allocation histories passed. The 132 clone refusals split evenly between map and set. The source iterator completed its suffix after each refusal. There were 513 setup refusals, 989 mixed suffixes after cloning, and 165 complete Reference frames. Release and fatal ASan/UBSan native builds agreed. The checker, Reference and native export all refused a set iterator with the wrong tree.

`profile.py` measures construction by incremental insertion, opening, cloning, all reads, copying the observable frames to caller-owned storage and dropping both iterators and the tree. Across the 16 cases the Vive and Rust outputs matched. For 240 keys and 485 mixed reads the map took 170,036 guest instructions in Vive and 105,221 in Rust. The set took 175,098 and 94,167. These totals include setup and destruction. [Rust control](trace.rs) · [Full-history harness](check.py)

## Projected keys and values

`btree_keys` and `btree_values` return distinct position types over the same immutable map. Each can be cloned and read at either end. Its length is the number of remaining residents. Returned references retain the original map after both positions close. A caller cannot use a key position with a value reader or pair an iterator with another map of the same type.

At checked source `8d7138adf`, Rust 1.88 `BTreeMap::keys` and `BTreeMap::values` matched all 5,466 ordinary and 645 injected allocation histories in native release and fatal sanitizer builds. Reference independently reproduced 165 complete frames. There were 513 refusals before traversal and 132 refused clones, 66 per projection. Every refused clone left its original cursor usable. The original map and set iterator controls repeated all 6,111 histories as well.

The 16 whole-lifecycle profiles include building the map, creating and cloning positions, writing every selected item and remaining length, and releasing the tree. For 240 keys and 485 operations, Vive used 174,968 guest instructions for keys and 174,967 for values, versus Rust’s 103,194 and 104,646. The empty inputs used 3,879 and 3,878 against Rust’s 340 and 352. Run `check.py CORE OUT --projections` and `profile.py CORE OUT --projections` for the projection controls.

The language admits private record fields containing positions on the record’s exact immutable view. It checks exact owner identity on packing and unpacking. The isolated wrapper, a retained key, and the pre-existing heap field wrapper each returned 42 through both Reference and sanitized native code. The checker, Reference and C export all refused cross-owner packing, cross-owner unpacking, dropping the live parent, ordinary storage, a mutable wrapper, a two-field wrapper and a public wrapper. The complete Core proof aggregate passed 190/190 on `e4cbabfde`. `ScopedRecords.same_root_transfer` uses `propext` and proves the two accepted transfers retain the same source slot.
