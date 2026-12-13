# Named host results

A public, non-generic Core procedure can return several words through one C call. In the [`three` fixture](results.vive), the caller supplies `seed`. The procedure initializes the three vacant word slots. With a seed of 7 it returns 7, 8 and 9.

```vive
pub proc three in a?:word seed:word b?:word c?:word ok = c b a err =
  set a seed
  add b seed 1
  add c seed 2
  return ok
end
```

## Return through pointers

The default wrapper takes live inputs in declaration order, followed by one writable pointer per success result. A physical frame selects initially vacant words live on success in formal order. The `ok` clause above lists `c b a`, and the caller supplies pointers for `a b c`. A logical function uses `->` order, including returned inputs taken by value.

```c
bool vive_three(uint64_t seed, uint64_t *a, uint64_t *b, uint64_t *c);
```

The caller supplies live storage for each nonempty view and an aligned writable
word for each result. Results must be disjoint from each other and from every
nonempty view. A zero-length view may use a result's address. Read-only views
may still overlap each other. Multi-result wrappers check all ranges before
running the procedure.

The wrapper writes all result words only after a successful return. An ordinary
refusal or a fault returns false and preserves every result pointer's contents,
even if the procedure declared one of those words live on its error exit.
Earlier writes to mutable byte views remain visible.

## Return a value to C or Rust

From `core/` with the [compiler built](../../README.md#try-it), emit the same procedure with a struct result.

```sh
out=$(mktemp -d)
.lake/build/bin/nativeC export-many --rust-bindings bench/host-results/results.vive "$out" \
  three vive_three --value-root vive_three
cat "$out/vive_three.h"
```

`--value-root` selects the public C symbol within its source group. The command writes the implementation to `vive_three.c`, the declaration to `vive_three.h`, and the Rust binding to `vive_three.rs`. The header declares `struct vive_three_result vive_three(uint64_t x1)`. `export-local` includes the same result type in the calling translation unit. Other symbols in the group keep their pointer signatures. Regenerating the symbol in pointer mode removes its generated value header.

The type `struct vive_three_result` contains `bool ok` followed by one
`uint64_t` per success result. The members are `out_a`,
`out_b` and `out_c` for `three`. A name containing a hyphen uses `outN`, where
`N` is its zero-based position. On success the fields hold the checked words.

The `frame_shape` fixture also returns `pcm` on refusal. Its struct has
`bool refused` after `bool ok`. With a rate of 0, `refused` is true and
`out_pcm` contains the returned count. With a rate of 1 the worker faults.
Both flags are false and every result field is zero. An invalid input range
also returns zeros. Edits made before a refusal or fault remain visible.
The [C caller](host.c) and [Rust caller](host.rs) check all three worker outcomes.

Link the generated C and include the Rust file to call `vive_three::call(seed)`. Its `Output` has the same `ok` and named fields as the C result. The Rust binding lends a `&[u8]`, `&mut [u8]` or `&[u64]` for a `bytes`, `mutbytes` or `span` argument and supplies the pointer and length. An entry with foreign providers exposes an `unsafe` call because the caller must uphold their additional preconditions. Regenerating the symbol without Rust bindings removes its generated Rust file. [Native export manual](../../tools/native.md)

## Compare success, refusal and fault

In the reference interpreter, `runHostObserved` exposes the results as
`RunReport.outputs`, a list of name/value pairs. The list is empty after
refusal or fault. `RunReport.word` extracts a single result. From the
checkout root, try the [positional CLI](../../spec/SPEC.md#vc-013).
It also accepts `main` with live inputs. For example, save
`pub fn main(src:bytes):word => src.len` in `count.vive` and run
`./vive run count.vive main hex:aa55` to get `"result":2`.
A [service entry](../../spec/SPEC.md#reference-execution-options)
reports physical `rows`.

<!-- vive:run -->
```sh
./vive run core/bench/host-results/results.vive three 7
```

```json
{"status":"ok","result":[7,8,9]}
```

On refusal, `result` is null. A nonempty refusal payload appears in
`error`. A completed byte store still appears in `mutableBytes`.
Here `copy_pair` copies the first byte and refuses
when the second byte is absent.

<!-- vive:run -->
```sh
./vive run core/bench/host-results/results.vive copy_pair hex:aa hex:0000
```

```json
{"status":"err","result":null,"mutableBytes":[[170,0]]}
```

`advance` increments an editable scalar before reading a byte. With two
bytes and an initial cursor of 1, the read refuses at position 2.

<!-- vive:run -->
```sh
./vive run core/bench/host-results/results.vive advance hex:0102 1
```

```json
{"status":"err","result":null,"edits":{"cursor":2}}
```

`ByteRanges.export_results_iff` connects the wrapper's range checks
to the modeled compatible loans. Host allocation lifetime and C compilation
remain outside that model.

From `core/`, run the [harness](check.py) with `vive` and `nativeC` built and a C11 compiler on `PATH`.

```sh
python3 bench/host-results/check.py --rustc rustc
```

The [C caller](host.c) exercises output order, aliasing and publication on each exit. The [Rust caller](host.rs) uses the 2024 edition. Omit `--rustc rustc` for the Reference and C checks alone. Add `--sanitize` to instrument the C caller with address and undefined-behavior sanitizers.
