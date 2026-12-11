# Metadata for an exact immutable byte view

A checked procedure can return a private position tied to one of its immutable
byte inputs. The position contains its library fields. Naming the input as
its root adds no pointer or runtime identity check. A caller uses the same
live descriptor to interpret those fields on either ordinary exit.

```text
private record Utf8Bytes anchored bytes size:word
proc utf8_bytes in data:bytes view?:Utf8Bytes@data prefix?:word bad?:word ok = view err = prefix bad
```

Here the library validates the full input and stores its length. A reader can
use the position with that input to fetch a byte. The checker establishes which
bytes the validation covered. The library defines what counts as valid UTF-8.
The existing prohibition on storing a borrowed byte descriptor in a record or
generic container still applies. A raw mutable descriptor cannot serve as the
root. A mutable input may lend a temporary immutable view to a helper that
returns only a scalar. [Vive library client](raw-view.vive)

Projected call arguments share the caller's slot index even when their
boundaries differ. A position that enters or leaves a call therefore requires
its root as a bare argument. For `FF 61`, validating the ASCII suffix and
then using its witness on the whole input would certify an invalid leading
byte. For `C3 A9`, validating the whole input and then using the witness on
the second byte would treat a continuation byte as a valid first byte. This
rule also applies to a position returned on refusal and to either root of a
paired position. A helper can validate a projected input locally, and a
separate argument can still receive an unrelated shared projection.
[Suffix case](projected-open.vive) · [Parent case](projected-read.vive) · [Paired example](paired-views.vive)

A paired position requires two distinct fields, each with a shared root.
The [invalid pair](../../spec/examples/mutable-position-pair.vive) uses
`mutbytes` as one root. The checker points to the pair declaration.

Lean connects the admission rule to the interpreter's actual argument
preparation. At a witnessed formal position the callee receives the complete
original value, and the call holds no projected parent to replace there on
return. The native experiment exercised 645 single-view and five paired-view
calls per Clang profile against Rust 1.88. The Core interpreter matched the
same cases, preserved the input regions, and made no modeled allocations.
Eight misuse programs were rejected by both the checker and native exporter.
The scalar host exporter also rejected a proposed API returning a scoped
position. In the paired edition, the owning and safe Rust source exporters also reject freestanding single and paired positions. Rust source generation requires word locals, so it rejects even the scalar-result `raw_first` helper that uses a position locally. The typed C exporter admits that helper. [Proof](Positions.lean) · [Rust host](positions.rs) · [Recorded results](results/byte-positions.json)

From `core/`, set `LEAN_PATH` to the candidate's `.lake/build/lib/lean`.
Use a Clang driver with the matching AddressSanitizer and UndefinedBehaviorSanitizer
runtimes. The test writes the full command lines, Rust inputs and outcomes,
and generated C to the chosen output directory.

```sh
python3 bench/utf8/positions.py /tmp/vive-byte-positions --clang clang-18
```
