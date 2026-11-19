# Independent finite allocation rules

These expectations were written from maintained source before the candidate permission and runtime feedback. They are not measured output.

- `core/std/owned_hash_map.vive` declares `HmBucket<K,V>` as hash/key/value and `HashMap` as slots plus mask. With both generic arguments `word`, the bucket is three `uint64_t` fields. `core/Vive/Core/CLayout.lean` emits those three fields as an ordinary C struct, and CLayout/Types maps word to uint64_t, giving 24 bytes under the existing Linux C ABI.
- `hm_buckets` starts from zero, doubles and floors a nonempty backing at eight. It fits desired live entries using raw cap minus cap/4, so reserve 1 chooses eight raw buckets (usable six), and reserve 7 chooses sixteen (usable twelve).
- `core/runtime/vive_core.h` `vv_slots_reserve_mode` requests count*(elem_size+1), with element bytes followed by one membership byte per bucket. Thus eight buckets request 200 bytes and sixteen request 400. It returns immediately for zero capacity.
- `hm.rehash` allocates the next table before `slots.release_empty` of the previous empty backing. In the reserve-zero successful-insert case, release of the old NULL table precedes the final allocated-table free. These are actual callback expectations, not inferred logical owner counts. No reallocating existing backing is involved.
- On first allocation refusal, reserve-zero init already published its zero-capacity map, so the insertion Err keeps that map until its NULL backing release. Reserve-one init refusal publishes no map and makes no free callback.
- `Reference/Primitive.lean` request returns immediately for n=0 without incrementing attempts; indexed record storage is supported. Reference checks final value words, attempts, no held elements and no fault. It does not expose native callback bytes/order.

The duplicate branch of hm_write drops incoming scalar copies and keeps the resident pair. The actor checks flag zero, len one, unchanged capacity and unchanged Source scalar inputs. Since it performs no lookup, this does not independently observe the resident key/value payload.
