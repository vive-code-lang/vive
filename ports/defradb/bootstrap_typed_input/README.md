# Bounded typed field input

`decode_field` turns a borrowed byte frame into an owned [typed field](../bootstrap_typed_fields/README.md). `put_frame` also installs the decoded value into a vacant document slot. In both cases the caller can overwrite its input after a successful copy. The [binary client](../bootstrap_typed_client/README.md#version-1) embeds these frames in requests.

## Run the caller

From the Vive root, use the [Core toolchain](../../../core/README.md), Clang, `ar`, Python 3 and a Rust compiler supporting edition 2024. `build.sh` generates a Rust API and links the caller against the native Vive implementation. Set `CC` or `RUSTC` to choose a compiler. [Build script](build.sh) · [Rust caller](client.rs)

```sh
(cd core && lake build nativeOwn)
here=ports/defradb/bootstrap_typed_input
work=$(mktemp -d)
VIVE_STDLIB="$PWD/core/std" sh "$here/build.sh" "$PWD/core" "$work/build"
printf '\002\001' | "$work/build/field-input" 0 -
```

The bytes `02 01` select Boolean true. The output has three tab-separated columns, `ok`, `bool(true)` and `absent`, for the insertion result and the two slots. Pass more `SLOT FILE` pairs to use the same document. `-` reads standard input. The caller reads up to 66 bytes so an oversized frame reaches the decoder, then drops its input before projecting the stored fields. Text prints in hex.

## Decode one frame

The borrowed view determines the frame boundary. Its first byte selects the kind, followed by at most 64 payload bytes.

| Kind byte | Value | Payload |
| --- | --- | --- |
| 0 | Null | Empty |
| 1 | Signed 64-bit integer | Eight bytes, big-endian two’s complement |
| 2 | Boolean | One byte, 0 or 1 |
| 3 | Text | Strict UTF-8, including empty text and embedded NUL |
| 4–7 | Float, list, time, blob | Unsupported |
| 8–255 | Unknown | Unsupported |

| Reason | Condition |
| --- | --- |
| 2 | The frame exceeds 65 bytes. The decoder checks size first. |
| 1 | The tag is missing or the supported payload is malformed. |
| 256 + kind | The tag is unsupported in a frame within the size bound. |
| 3 | Allocation of a supported value fails. |
| 4 | `put_frame` decoded a value, but the slot is occupied or out of range. |

`put_frame` reports a decoding failure before accessing the document. On reason 4 it releases the decoded value. Existing fields survive either refusal.
