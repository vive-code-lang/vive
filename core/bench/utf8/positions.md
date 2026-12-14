# Metadata for an exact immutable byte view

A function can return an opaque position tied to one of its immutable
byte inputs. The position contains its library fields. Naming the input as
its root adds no pointer or runtime identity check. A caller uses the same
live descriptor to interpret those fields on either ordinary exit.

```vive
import std.utf8_core (utf8_validate)

pub opaque record Utf8Bytes anchored bytes size:word

pub fn utf8_bytes data:bytes -> view:Utf8Bytes@data ! prefix bad:word
  invoke utf8_validate data prefix bad ?
  return Utf8Bytes(move prefix)
```

On success the position stores the full byte length. On refusal, `prefix` is
the length of the valid prefix in bytes and `bad` is the [error length](README.md).
An error length of zero means the final scalar is incomplete. A reader can use
the position with that input to fetch a byte. The checker establishes which
bytes the validation covered. The library defines what counts as valid UTF-8.
A scoped record may also hold bytes borrowed from its exact view. The position
cannot be stored in an ordinary record or used as a generic element. A raw
mutable descriptor cannot serve as the root. A mutable input may lend a
temporary immutable view to a helper that
returns only a scalar. [Vive library client](raw-view.vive)

In a physical Core call, a projected byte argument can share the caller's
slot index even when its boundaries differ. A position that enters or leaves
a call requires its exact root as a bare argument. For `FF 61`, validating the ASCII suffix and
then using its witness on the whole input would certify an invalid leading
byte. For `C3 A9`, validating the whole input and then using the witness on
the second byte would treat a continuation byte as a valid first byte. This
rule also applies to a position returned on refusal and to either root of a
paired position. A helper can validate a projected input locally, and a
separate argument can still receive an unrelated shared projection.
To keep a suffix position, first bind `using tail := data[at,count]`.
Pass `tail` to both `utf8_bytes` and `utf8_byte`.
[Suffix case](projected-open.vive) · [Parent case](projected-read.vive) · [Paired example](paired-views.vive)

A paired position requires two distinct fields, each with a shared root.
`text_pair` validates the first view under `using on fail`. If the second
refuses, the first position closes. On success, `TextPair(move left, move right)`
transfers both positions with their original view identities.
The [invalid pair](../../spec/examples/mutable-position-pair.vive) uses
`mutbytes` as one root. The checker points to the pair declaration.

Lean connects the admission rule to the interpreter's actual argument
preparation. At a witnessed formal position the callee receives the complete
original value, and the call holds no projected parent to replace there on
return. The native experiment exercised 645 single-view and five paired-view
calls per Clang profile against Rust 1.88. The Core interpreter matched the
same cases, preserved the input regions, and made no modeled allocations.
The checker and native exporter each reject nine misuse programs.
Both `nativeC export` and `nativeC bind-rust` accept the scalar results of
`raw_first` and `right_first`. They refuse to expose the opaque positions
returned by `utf8_bytes` and `text_pair`. Keep the views and positions inside
Vive when exporting these operations. [Proof](Positions.lean) ·
[Rust host](positions.rs) · [Recorded experiment](results/byte-positions.json)

From `core/`, build `vive` and `nativeC`. `lake env` supplies the Lean library paths.
Use a Clang driver with the matching AddressSanitizer and UndefinedBehaviorSanitizer
runtimes. The test writes the full command lines, Rust inputs and outcomes,
and generated C to the chosen output directory.

```sh
lake env python3 bench/utf8/positions.py /tmp/vive-byte-positions --clang clang-18
```
