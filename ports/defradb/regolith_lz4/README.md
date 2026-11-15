# Expand an overlapping LZ4 match

Use this checked routine for overlapping LZ4 match expansion. It is one decoding operation, not a complete Regolith storage engine. Rust DefraDB at `76e33a06` uses Regolith 0.2.1 at `3c360708` for storage.
Regolith decodes LZ4 SSTable blocks with `lz4_flex` 0.11.6. Its safe decoder
checks the offset and available output before extending a borrowed byte slice.

`expand_match` copies forward from `start` to `stop` into the same slice at
`dest` and returns the next destination cursor. When the destination is ahead
of the source, later iterations can read earlier writes. The Rust adapter
replaces the scalar loop in `SliceSink::extend_from_within_overlapping`.
The decoder handles single-byte fills separately. Its safe Rust code calls a
bridge that borrows the output slice for one synchronous native call.
[Adapter patch](upstream.patch), [Rust bridge](bridge/lib.rs).

For the owned size-prefixed decode used by Regolith, the safe sink reserves
the declared capacity and keeps the vector length at the initialized prefix.
It appends literal bytes and disjoint matches directly. Before the checked
overlapping copy, it initializes just that match's destination. The slice
adapter therefore receives initialized Rust bytes throughout. This path
uses the original safe-encode and safe-decode feature pair.

On 30 captured SSTable blocks containing 240,085 decoded bytes, the marked
decoder loop used 432,818 guest instructions in stock Rust and 258,605 with
this sink and the checked Clang provider from Vive `f13ca28b`. The same
prefix policy with a scalar Rust match used 260,792. Tuned safe Rust using
`extend_from_within` used 249,546. Most of the improvement comes from
avoiding initialization of the entire output at allocation. Input loading
and output verification are outside these counts.

Copy `bridge/` into the vendored `lz4_flex` crate as `vive-regolith-lz4/` and
apply the adapter patch there. Emit the native provider from the Vive checkout
and link its object with the Rust executable.

```sh
core/.lake/build/bin/nativeC export ports/defradb/regolith_lz4/expand.vive expand_match vive_regolith_expand > expand.c
cc -std=c11 -O3 -fPIC -I core/runtime -c expand.c -o expand.o
```
