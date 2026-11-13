# Existing Core UTF-8 validation through Surface (#401)

Freeze Source, provider revision and 33 manual whole-root plus six window
histories before execution. `validate` preserves the existing provider's complete
Ok(length)/Err(completed-scalar-prefix,continuation-ordinal) outcome. Zero ordinal
means truncation and is an ordinary error, not a trap. `valid` reuses the same33
histories as a Boolean projection; it adds no independent numerical holdouts.

The byte-sequence acceptance oracle follows
[RFC3629 section4](https://www.rfc-editor.org/rfc/rfc3629.html#section-4): exclude
overlong forms, surrogates, out-of-range scalars, stray continuation bytes and
truncation. Include NUL, BOM and noncharacters as valid scalar encodings. This is
encoding validation, not assignment, normalization, grapheme counting or string
ownership. The error payload contract is Core's retained interface, not an RFC
error taxonomy. Literal expectations were not produced by the decoder.

Exercise empty, boundary2/3/4-byte scalars, eight-byte fast blocks, sequences
crossing those blocks, every continuation position, valid prefixes, selected
windows and geometry traps. Normal Source/Core/Reference/native routes must
preserve full outcomes and readonly backing/canaries; traps leave output
sentinels unchanged. Success leaves the inactive error word canonical zero.
No duplicate decoder, Core source/ABI/lock change, general Unicode text API,
performance or whole-agent efficiency claim follows.
