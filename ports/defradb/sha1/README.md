# Streaming SHA-1 for historical UUIDv5 names

The checked Vive procedures are `sha1_start(context)`, `sha1_update(context, input)`, and `sha1_final(context, digest)`. Give each live stream its own 92-byte writable context. Updates accept arbitrary byte chunks, including empty input. Finalization writes the 20-byte digest in big-endian order and consumes the context. Call start again to reuse it. Input, context and output regions must be disjoint. All state and scratch fit in the context. The maximum message length is `2^61 - 1` bytes.

DefraDB derives its historical UUIDv5 from the 16 namespace bytes followed by the bytes of the canonical CID text. A caller can pass those two pieces in separate updates. The caller takes the first 16 digest bytes and sets the UUID version and variant. SHA-1 here serves that existing identifier scheme.

From the repository root with `nativeC` built, compile the stdin example.

```sh
out=$(mktemp -d)
src=ports/defradb/sha1
core/.lake/build/bin/nativeC export-many "$src/sha1.vive" "$out" \
    sha1_start vive_sha1_start sha1_update vive_sha1_update sha1_final vive_sha1_final
cc -std=c11 -O2 -Icore/runtime "$out"/*.c "$src/example.c" -o "$out/sha1-example"
printf abc | "$out/sha1-example"
```

The result is `a9993e364706816aba3e25717850c26c9cd0d89d`. [C signatures](sha1.h)

To enable the in-tree SHA provider for this example or an application that
imports UUIDv5, pass `--use-module "$src/block.vive" "$src/native_block.vive"
--trust-foreign-module "$src/native_block.vive"` to nativeC and add
`"$src/sha1_native.c"` to the C link. The public procedures and context layout
are the same. Unsupported machines run the checked compression rounds.
