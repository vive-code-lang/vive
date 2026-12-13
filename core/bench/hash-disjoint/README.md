# Simultaneous mutable hash lookup

`map_get_disjoint_mut` resolves a borrowed slice of keys and returns a `MapDisjoint` ticket and `slots<V>` in query order. A present key occupies its query position. A missing key leaves that position vacant. Duplicate queries for the same **present** bucket refuse the batch and return the original map. Repeated misses can coexist. Callers may hold several original values at once, swap them, mutate them, or replace them.

The ticket retains each original resident key, cached hash and bucket position. `map_disjoint_close` accepts exactly one value in every occupied query position. A missing value or a displacement into a previously vacant position returns the ticket and projection unchanged so the caller can correct them. All plan and result storage is reserved before any resident moves. The type checker prevents a client from dropping the ticket, reusing the map during a batch or opening a batch across an outstanding shared map loan. Rust lends mutable references and panics on repeated hits. Vive transfers linear values and can refuse an allocation.

The [shared fixture](fixture.vive) builds the map and query buffer in the same order for both key types. `open_batch` releases the queries on either exit. The [word-key receiver](receiver.vive) edits occupied slots in place and takes two owners out together to swap them. It also tries to close an incomplete or displaced projection, corrects the positions and closes the ticket. The [owned-key receiver](owned_keys.vive) reads only occupied slots, then drains the restored map to check the original key/value pairs.

The two suites at `8648cf8d` use issuer `36fcf7a4`. Both compile the concrete Vive receiver, compare release and fatal ASan/UBSan/LSan native runs against Rust 1.88, and interpret selected histories independently.

| Receiver | Ordinary histories | Denied allocation attempts | Reference histories |
| --- | ---: | ---: | ---: |
| Word keys, owned values | 5,100 | 1,730 | 149 |
| Owned keys, owned values, independent equal-content query keys | 120 | 474 | 58 |

The first receiver compares every selected tag and the complete final map. It covers 1,272 rejected repeated-hit batches, 1,548 accepted batches with repeated misses, 144 two-owner swaps, 698 distinct equal replacements, 314 missing-value close refusals and 182 same-count displaced-value close refusals. Allocation IDs distinguish an intact original from a replacement with equal contents.

The second receiver follows 720 original key allocations, 720 original values and 400 query allocations in the ordinary histories. It drops the query vector before draining the map, checks each original key/value pair, and compares allocator IDs and destruction order with a no-query baseline. Its stock Rust map uses boxed two-word keys and independent query boxes of equal contents. [Value histories](check.py) · [Owned-key histories](check_owned.py) · [Rust control](stock.rs)

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation). Compare the returned values and restoration of the complete map.

```sh
python3 bench/hash-disjoint/check.py --issuer "$PWD" --out "$(mktemp -d)/map-values"
```

For a query built from independent heap owners, use `check_owned.py` with the same options and a fresh output directory.
