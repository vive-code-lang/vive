# Consuming UTF-8 byte vectors and editing string tails

`utf8_string_from_byte_vector` takes an owning `ByteVector`. It returns a string on success. On malformed input the caller gets the original vector, the valid prefix length and Rust’s error length. An incomplete suffix has error length zero. `utf8_string_into_bytes` transfers the same backing in the opposite direction. The vector stores contiguous initialized octets in a `buffer<u8>` and a separate byte capacity. The backing allocation can round up to a multiple of eight bytes. [Byte vector](../../std/byte_vector.vive) · [String operations](../../std/utf8.vive) · [Scalar removal](../../std/utf8_view.vive)

Truncation leaves an oversized request unchanged and refuses a cut inside a Unicode scalar. Pop returns the last scalar or takes the empty exit. Clearing, popping and truncating retain capacity. The compiler rejects changing the string while an anchored view is still live. [Typed caller](history.vive) · [Borrow rejection](borrowed.vive)

## Run the ownership check

From `core/`, run `lake build vive nativeC` and select Rust 1.88.0. The runners write to fresh child directories and need a C compiler with address and undefined-behavior sanitizers.

```sh
export CC=gcc RUSTC=rustc
out=$(mktemp -d)
python3 bench/utf8-owned-bytes/check.py "$PWD" "$out/transfer"
```

To compare instruction counts, set `baseline` to a checkout containing the earlier raw probe and its built `nativeC`. Run `python3 bench/utf8-owned-bytes/profile.py "$PWD" "$baseline" "$out/profile"` with Valgrind installed. Each raw scan uses its own checkout’s probe, compiler, library and runtime headers, so the difference includes compiler changes.

## Ownership and validation

Rust 1.88 uses actual `String::from_utf8`, `FromUtf8Error::into_bytes`, `String::into_bytes` and the ordinary tail-edit methods. The release and sanitizer hosts compare the full result bytes, scalar, error offset and length, capacity and the allocator's attempts. A parameterized run grows the vector, stores an invalid byte beyond the logical end, then validates the shortened vector. Malformed leads and continuations are also placed in each of the four two-byte lanes at different word offsets. [Rust caller](stock.rs) · [Allocator observer](native.c) · [Reference](../../tests/integration/ReferenceCases.lean)

Across 15,412 ordinary histories and 1,475 injected failures, 15,738 cases reached transfer. Every live allocation kept its address, byte size and original ordinal through conversion and tail editing. There were 1,149 initial allocation refusals and 326 refused growths that kept the original vector. The interpreter reproduced 153 full frames. A separate corpus passed through the consuming constructor in optimized and fatal-sanitizer builds. Each matched Rust on 1,362,076 inputs, including all Unicode scalar values and every byte pair. Both the returned bytes and Rust's exact error position and length agreed, including 907,991 inputs at protected page edges. [History receiver](check.py) · [Complete corpus](check_corpus.py)

The packed-word validator in this study checks each loaded word against the logical boundary and zero-pads the end. For runs of two-byte characters it recognizes four pairs in one word. The theorem proves the shortcut accepts exactly four well-formed two-byte scalars for all 64-bit inputs, including the exclusion of overlong C0/C1 leads. [Proof](PackedUtf8.lean)

## Instruction counts

Callgrind measured the indicated operation on 65,536 input bytes. Construction of the source byte vector, copying the result for comparison and destruction are outside the region. Every run compares the full returned contents. [Vive workload](measure.vive) · [Rust workload](measure.rs) · [Measurement driver](profile.py)

| Operation and input | Vive | Rust 1.88 |
|---|---:|---:|
| Consume ASCII bytes | 67,656 | 28,736 |
| Consume repeated two-byte scalars | 385,072 | 688,179 |
| Consume mixed ASCII, two-, three- and four-byte text | 1,318,979 | 704,563 |
| Return the byte vector | 21 | 22 |
| Truncate ASCII at its midpoint | 40 | 34 |
| Pop the last ASCII scalar | 73 | 31 |
| Clear the string | 21 | 23 |

The first byte-at-a-time owning implementation used 163,894 instructions for ASCII, 2,359,347 for the two-byte input and 1,577,014 for mixed text. The existing borrowed-input validator retained its earlier instruction count in all 13 raw-scan cells. The comparison reports guest instructions; it does not estimate elapsed time.
