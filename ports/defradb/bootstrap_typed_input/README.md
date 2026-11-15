# Bounded typed field input

This component decodes bounded typed input before it can enter a collection. Run the witness below to exercise admission and ownership; the [typed client](../bootstrap_typed_client/README.md) composes it into a request protocol. `decode_field` reads one borrowed frame and returns an owned Field or a numeric refusal reason. The input view supplies its boundary. One frame contains one kind byte followed by zero to 64 payload bytes. Integer bits, boolean values and UTF-8 validation are decoded in checked Vive. On success the Field owns its text independently of the caller.

| Kind byte | Value | Payload |
| --- | --- | --- |
| 0 | null | Empty |
| 1 | signed 64-bit integer | Exactly eight bytes, big-endian two’s complement |
| 2 | boolean | Exactly one byte, either 0 or 1 |
| 3 | text | Strict UTF-8, including empty text and embedded NUL |
| 4, 5, 6, 7 | float, list, time, blob | Unsupported |
| 8 through 255 | unknown | Unsupported |

The decoder returns reason 1 for missing tags and malformed supported payloads, 2 for inputs longer than 65 bytes, and 3 when a supported value cannot be allocated. The size bound is checked first. On an admissible-size frame, every unsupported kind returns `256 + kind` regardless of its payload.

`put_frame` inserts into an empty, in-range document slot. It returns the decode reason before touching the document if the frame is refused. A successfully decoded value with an occupied or out-of-range slot returns reason 4 and releases the unused value. Existing fields survive either refusal. Slots and kind bytes belong to this local value-frame library. The surrounding command protocol, persistence, collection selectors and GraphQL are separate interfaces.

## Run the caller

Use a Core directory with the recovered `27cf85e1` owning exporter and its runtime. The script compiles a native Rust caller and the generated Vive implementations. Supply an unused output directory and set `RUSTC` if the Rust compiler is outside the shell path.

```sh
here=ports/defradb/bootstrap_typed_input
sh "$here/build.sh" /path/to/core /tmp/field-input-build
printf '\002\001' | /tmp/field-input-build/field-input 0 -
```

The output is `ok<TAB>bool(true)<TAB>absent`. Pass further `SLOT FILE` pairs in the same invocation to reuse the same two-slot document. Each output line contains the insert result and the values of slots zero and one. Text is printed as hexadecimal bytes. The host reads at most 66 bytes per input, which lets the Vive decoder report an oversized frame. The caller overwrites and drops the input buffer before asking Vive to project the stored fields.
