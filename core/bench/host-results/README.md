# Named host results

A public, non-generic Core Values procedure can return several words to C.
An entry with no vacant word takes just its live inputs and returns a C
`bool`. In-place operations can report success or refusal without an output pointer.
Each vacant formal must be a `word` included in the successful exit. The wrapper
takes the live inputs in their declared order, then one writable `uint64_t *` per
vacant formal in its declared order. The order of names in the `ok` clause has
no effect on the ABI. A single output retains the existing trailing pointer.

```vive
proc frame in src:bytes dst:mutbytes channels:word rate:word bps:word maxBlock:word pcm?:word consumed?:word ok = pcm consumed err =
```

The corresponding C declaration is

```c
bool vive_frame(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                uint64_t channels, uint64_t rate, uint64_t bps, uint64_t max_block,
                uint64_t *pcm, uint64_t *consumed);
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

To return the words as a C value, add `--value-root C_SYMBOL` after the
procedure/symbol pairs in the same source group. The designated symbol takes
only the live inputs. For example, `nativeC export-many results.vive out three
vive_three --value-root vive_three` emits `out/vive_three.c` and a C11 header
`out/vive_three.h`. An embedded `export-local` includes the same type in its
generated code. Regenerating a symbol in pointer mode removes its generated
value header. Other symbols in the group retain their pointer signatures.

`nativeC export-many --rust-bindings results.vive out three vive_three --value-root vive_three`
also emits `out/vive_three.rs`. Link the generated C and include the Rust file
to call `vive_three::call(seed)`. Its `Output` has the same `ok` and named word
fields as the C result. A `bytes`, `mutbytes` or `span` input becomes a
call-scoped `&[u8]`, `&mut [u8]` or `&[u64]`. The wrapper supplies each
pointer and length. An entry with foreign providers exposes an `unsafe` call
because the caller must uphold their additional preconditions. Regenerating
the symbol without its Rust binding removes the generated Rust file.

The type `struct vive_three_result` contains `bool ok` followed by one
`uint64_t` per vacant formal in declaration order. The members are `out_a`,
`out_b` and `out_c` for `three`. A name containing a hyphen uses `outN`, where
`N` is its zero-based position among the results. On success the fields hold
the checked words. Refusal, fault or invalid input ranges return `ok == false`
with all result words zero. Incoming view permissions and writes performed
before failure have the same behavior as the pointer form.

In the reference interpreter, `runHostObserved` exposes the results as
`RunReport.outputs`, a list of name/value pairs. The list is empty after
refusal or fault. The one-word CLI and `RunReport.word` retain their scalar
interface. `ByteRanges.export_results_iff` connects the wrapper's range checks
to the modeled compatible loans. Host allocation lifetime and C compilation
remain outside that model.

From `core/`, build `vive` and `nativeC`, then run
`python3 bench/host-results/check.py --sanitize`.
Pass `--rustc rustc` to exercise the Rust caller as well.
