# Streaming SHA-1 for historical UUIDv5 names

DefraDB’s UUIDv5 scheme hashes the 16 namespace bytes followed by the ASCII bytes of the canonical CID text. Feed each piece in its own update. The [UUID writer](../docid_v5/uuid.vive) takes the first 16 digest bytes and sets the version and variant bits. For the complete path from a serialized composite to a document ID, use the [genesis identity tool](../genesis_identity/README.md).

## Hash stdin

From the Vive repository root, build the [C example](example.c) with the [Core toolchain](../../../core/README.md) and a C11 compiler. `printf` supplies the three bytes `abc` without a newline.

Build the native exporter once with `(cd core && lake build nativeC)`.

<!-- vive:run -->
```sh
src=ports/defradb/sha1
out=$(mktemp -d)
core/.lake/build/bin/nativeC export-many "$src/sha1.vive" "$out" \
  sha1_start vive_sha1_start sha1_update vive_sha1_update sha1_final vive_sha1_final
cc -std=c11 -O2 -Icore/runtime "$out"/*.c "$src/example.c" -o "$out/sha1-example"
printf abc | "$out/sha1-example"
```

```text
a9993e364706816aba3e25717850c26c9cd0d89d
```

## Stream a message

Allocate a separate 92-byte writable context for each active stream. The context, input and output regions must be disjoint. [Checked procedures](sha1.vive) · [C declarations](sha1.h)

1. Call `sha1_start(context)` to initialize the state.
2. Feed chunks in order with `sha1_update(context, input)`. Empty chunks are valid. The complete message can contain up to `2^61 − 1` bytes.
3. Call `sha1_final(context, digest)` to write the 20-byte digest in big-endian order. Finalization consumes the context. Call `sha1_start` again before reusing it.

## Using native compression

From the same shell, add the module substitution and assembly permission to the export. Then rerun the `cc` and `printf` lines above. The [selected implementation](native_block.vive) uses [SHA-1 instructions](../../../core/std/native/sha1.vive) on supported processors and checked rounds on other processors. The context layout and streaming calls are identical.

```sh
core/.lake/build/bin/nativeC export-many "$src/sha1.vive" "$out" \
  sha1_start vive_sha1_start sha1_update vive_sha1_update sha1_final vive_sha1_final \
  --use-module "$src/block.vive" "$src/native_block.vive" \
  --trust-asm-module "core/std/native/sha1.vive"
```

Run the [streaming regression](../sha256/check_native.py) with Python 3 and Clang after changing the provider. It compares complete contexts after each chunk and final digests against Python’s `hashlib` for both SHA-1 and SHA-256, with native dispatch enabled and with assembly disabled. It also checks that refused updates preserve the supplied context.

```sh
python3 ports/defradb/sha256/check_native.py
```
