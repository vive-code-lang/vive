# Streaming SHA-256 for DefraDB block CIDs

DefraDB hashes the serialized DAG-CBOR bytes to obtain a block digest. The [CID writer](../cid_frame/README.md) wraps that digest in a SHA2-256 multihash and a CIDv1 with the DAG-CBOR codec. The [verification adapter](../block_verify/README.md) hashes the stored bytes again to compare them with the claimed digest.

## Hash stdin

From the Vive repository root, build the [C example](example.c) with the [Core toolchain](../../../core/README.md) and a C11 compiler. `printf` supplies the three bytes `abc` without a newline.

Build the native exporter once with `(cd core && lake build nativeC)`.

<!-- vive:run -->
```sh
src=ports/defradb/sha256
out=$(mktemp -d)
core/.lake/build/bin/nativeC export-many "$src/sha256.vive" "$out" \
  sha256_start vive_sha256_start sha256_update vive_sha256_update sha256_final vive_sha256_final
cc -std=c11 -O2 -Icore/runtime "$out"/*.c "$src/example.c" -o "$out/sha256-example"
printf abc | "$out/sha256-example"
```

```text
ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
```

## Stream a message

Allocate a separate 104-byte writable context for each active stream. The context, input and output regions must be disjoint. [Checked procedures](sha256.vive) · [C declarations](sha256.h)

1. Call `sha256_start(context)` to initialize the state.
2. Feed chunks in order with `sha256_update(context, input)`. Empty chunks are valid. The complete message can contain up to `2^61 − 1` bytes.
3. Call `sha256_final(context, digest)` to write the 32-byte digest in big-endian order. Finalization consumes the context. Call `sha256_start` again before reusing it.

## Using native compression

From the same shell, add the module substitution and assembly permission to the export. Then rerun the `cc` and `printf` lines above. The [selected implementation](native_block.vive) uses [SHA-256 instructions](../../../core/std/native/sha256.vive) on supported processors and checked rounds on other processors. The context layout and streaming calls are identical. Explicit `sha256_update_native` and `sha256_final_native` callers import [`native.vive`](native.vive) with the same assembly permission.

```sh
core/.lake/build/bin/nativeC export-many "$src/sha256.vive" "$out" \
  sha256_start vive_sha256_start sha256_update vive_sha256_update sha256_final vive_sha256_final \
  --use-module "$src/block.vive" "$src/native_block.vive" \
  --trust-asm-module "core/std/native/sha256.vive"
```

Run the [streaming regression](../sha256/check_native.py) with Python 3 and Clang after changing the provider. It compares complete contexts after each chunk and final digests against Python’s `hashlib` for both SHA-1 and SHA-256, with native dispatch enabled and with assembly disabled. It also checks that refused updates preserve the supplied context.

```sh
python3 ports/defradb/sha256/check_native.py
```
