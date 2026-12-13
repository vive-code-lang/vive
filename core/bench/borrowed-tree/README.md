# Borrowed ordered lookups

[Release timings and allocation counts](RESULTS.md)

Each run builds a [map](borrowed_map.vive) or [set](borrowed_set.vive) from empty, performs one lookup per inserted key, reads the resident data on every hit, and destroys the collection. Each resident key, map value, and transient query owns two words. The clients free each [query](../borrowed_lookup/inputs.vive) before reading the resident fields. Map probes alternate between reading the whole binding and reading just its value. The Rust controls use `BTreeMap::get_key_value`, `BTreeMap::get` and `BTreeSet::get`. C++ uses `std::map::find` and `std::set::find`.

Modes 0 and 2 insert and query in ascending order. Modes 1 and 3 follow the same permutation during insertion and lookup. The first two modes hit three quarters of the keys, the last two one quarter. Python computes the expected digest independently. The runner checks small sizes in the Vive interpreter and all three native implementations. At 4,096 and 65,536 entries, untimed allocation runs require balanced frees and exactly `3n` two-word payload allocations for maps or `2n` for sets.

Timing uses 24 balanced blocks with all six implementation orders, four complete lifecycles per sample, and a single physical CPU. Run from `core/` on a free core.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/borrowed-tree/measure.py \
  --out /tmp/vive-borrowed-tree --source-revision "$(git rev-parse HEAD)" --cpu 30
```
