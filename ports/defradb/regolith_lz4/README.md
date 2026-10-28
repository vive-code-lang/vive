# Expand an overlapping LZ4 match

Rust DefraDB at `76e33a06` uses Regolith 0.2.1 at `3c360708` for storage.
Regolith decodes LZ4 SSTable blocks with `lz4_flex` 0.11.6. Its safe decoder
checks the offset and available output before extending a borrowed byte slice.

`expand_match` copies forward from `start` to `stop` into the same slice at
`dest` and returns the next destination cursor. When the destination is ahead
of the source, later iterations can read earlier writes. The Rust adapter
replaces the scalar loop in `SliceSink::extend_from_within_overlapping`.
The decoder handles single-byte fills separately. Its safe Rust code calls a
bridge that borrows the output slice for one synchronous native call.
[Adapter patch](upstream.patch), [Rust bridge](bridge/lib.rs).

Copy `bridge/` into the vendored `lz4_flex` crate as `vive-regolith-lz4/` and
apply the adapter patch there. Emit the native provider from the Vive checkout
and link its object with the Rust executable.

```sh
core/.lake/build/bin/nativeC export ports/defradb/regolith_lz4/expand.vive expand_match vive_regolith_expand > expand.c
cc -std=c11 -O3 -fPIC -I core/runtime -c expand.c -o expand.o
```
