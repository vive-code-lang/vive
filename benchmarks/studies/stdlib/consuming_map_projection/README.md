# Consuming projections of prebuilt owning maps

The historical clients build a hash map or B-tree map with separately owned keys and values. Inside the Callgrind region, they move the map into its consuming key or value iterator, write projected residents to the caller's buffer, and destroy the iterator and its remaining backing. They hold the first projected owner across iterator destruction and release it before returning. Map preparation, buffer allocation, output checking and the outer wrapper free happen outside the region.

| Original checkpoint | Source | Checked hash scan | Marked Vive and Rust calls |
| --- | --- | --- | ---: |
| Isolated worker | `944b4e84` | Try each successive slot | 72 |
| Find worker | `10c67800` | Find the next occupied slot | 72 |
| Adjacent worker | `0294c3b8` | Try the adjacent slot, then find the next occupied slot | 72 |
| Positive ownership | `b95e8c0b` | Try each successive slot | 72 |
| C78 ownership qualification | `e36015d2` | Try each successive slot | 72 |

Each checkpoint includes both collections, both projections and nine argument vectors. The fixtures cover empty, one, dense 65, dense 257, a pruned table with 65 survivors, immediate abandonment, one yielded owner, alternating directions and a 128-element reverse prefix. The frame records the row count, unread count, held identity and every yielded identity, payload and remaining length. The client checks the untouched output buffer around and beyond the written rows. Hash projections retain each implementation's actual order. B-tree projections also check the requested ordered sequence.

## Run the original regions

The default runs one fixture per C77 source and one separate C78 fixture. Both checked and Rust programs run for each selected fixture. Linux x86-64 with Clang 18, Valgrind and Rust 1.88.0 was used for qualification. Cold checked builds also require the repository's pinned Lean toolchain.

```sh
export RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
./benchmarks/bench study stdlib-consuming-map-projection-instructions
./benchmarks/bench study stdlib-c78-consuming-map-projection-instructions
./benchmarks/bench study stdlib-consuming-map-projection-instructions -- --all --jobs 4 --output /tmp/consuming-c77.json
./benchmarks/bench study stdlib-c78-consuming-map-projection-instructions -- --all --jobs 4 --output /tmp/consuming-c78.json
```

Use `--stage positive --case tree-keys-sparse257` for one original pair, `--check-only` to execute without instrumentation, or `--all --archived-only` to validate the retained frames without building. `--traces DIR` keeps each fresh Callgrind profile. `--compiler before` and `--compiler after` issue the same recovered source graphs with `b5df8260c` and `c6014b6e7`. The unified compiler supplies the storage built-ins directly, so the staging step removes the earlier `import storage` declaration for this role.

The public preparation reuses the marked hash studies' compiler builds and original source blobs. Four small diffs restore the remaining collection source. The 11 transitive source files per checkpoint matched the original Git records, and the historical compiler inputs matched 440 files for C77 and 443 for C78. The checked clients preserve the original source with checkout-relative imports. Rust uses the original boxed owning payloads, fixed word hasher, standard library consuming iterators and optimization flags.

## Linux results

All 360 retained executable marks reproduced with their complete frames. The source-built historical issuers emitted all 20 original checked units byte for byte. These products and the two frozen issuers each reproduced all 360 original marks and frames. C78's four issued units equal the isolated and positive C77 units, and all 72 C78 counts agree with both of those checkpoints. The measured warm CLI defaults took 1.59 seconds for eight C77 regions and 0.50 seconds for two C78 regions on the Xeon Platinum 8573C. [Per-fixture counts and qualification](qualification-linux.json)

The positive sparse B-tree keys case used 66,606 checked instructions and 22,516 Rust instructions. Changing only the checked reserve argument from 2,056 to 257 preserved all 65 yielded owners and reduced the checked count to 25,482. The Rust B-tree accepts no capacity reservation and its count stayed at 22,516. The entire 41,124-instruction difference came from glibc allocation functions during destruction. Exclusive costs increased by 29,952 in `malloc_consolidate`, 11,136 in `unlink_chunk` and 38 in `_int_free_maybe_consolidate`, and decreased by two in `_int_free`. All other self costs still summed to 11,144. The existing guarded empty-first close saved 52 instructions at each reserve. The three compiler editions agreed on these measurements. [Ordered collection ownership issue](https://github.com/vive-code-lang/vive/issues/151)

To repeat the reserve control, first select `--stage positive --case tree-keys-sparse257 --cache /tmp/consuming-map`. The prepared program takes the same five argument fields as the original client.

```sh
for reserve in 2056 257; do
  valgrind --tool=callgrind --instr-atstart=no --callgrind-out-file=/tmp/consume-${reserve}.cg \
    /tmp/consuming-map/actors/historical-positive/tree-keys/vive 257 "$reserve" 1 0 260 \
    >/tmp/consume-${reserve}.out
done
cmp /tmp/consume-2056.out /tmp/consume-257.out
```

These counts cover the complete consuming operation on the five historical library graphs. Whole collection folds, allocator lifetime snapshots, current-library API coverage and elapsed time per iterator step have different denominators.
