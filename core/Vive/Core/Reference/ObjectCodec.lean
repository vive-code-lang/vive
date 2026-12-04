-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Plain
import Vive.Core.Reference.ObjectCodec.Published
import Vive.Core.Reference.ObjectCodec.Relations

/-!
# Inline object representation

`ObjectCodec.Stored data shape offset value` describes scalar member
bytes at physical positions. It uses a canonical word for each logical
value, with little-endian byte order, two’s complement for signed
integers, declared integer domains, boolean values 0 and 1, and the
complete bit pattern of a float. It recurses through fixed arrays and
products. `geometry` proves that the computed offsets follow declaration
order, keep members disjoint and fit inside their parent when product
alignments are positive.

`decode_iff` relates this judgment to the actual `readObject` decoder
over a fitting interval. A refusal means no logical value has those
member bytes. `Update` specifies the bytes of a write and preservation
of every other position, including interior and trailing padding.
For a fitted, aligned `bytePlain` shape, `plain_read` proves that every
representation decodes and `plain_member` excludes padding.
`encode_iff` identifies the unique result of `writeObject` by this
specification for any structurally typed, writable input.

`read_write` preserves the complete byte array when writing back a
decoded value. `write_read` recovers every representable input.
`normalized` describes the general store followed by a read. It retains
the low bytes and interprets them in the declared scalar domains,
including a refusal if a member's representation falls outside its
domain. `normalized_iff` characterizes exact recovery independently
of the initial bytes.

`certify` combines the physical view certificate with a check of
the layouts and declared value types in the lowered instructions.
`Plan.serial` and `Plan.worker` apply at arbitrary execution prefixes.
They use the initial typed frame, occupied input and literal intervals,
packed region inventory and provider contracts of `ByteOrigin`.
`Current.observedRead` and `Current.observedProject` express the
operation’s options in terms of `Stored`. `Current.observedWrite`
identifies its exact physical result. `Current.roundtrip` gives the
necessary and sufficient representability condition at a selected
write, and `Current.exact` discharges it for unrestricted 64-bit
integers, octets, floats and their aggregates.

`generated` and `describes_iff` relate the descriptor to the result
of computing its shape from the declared type. `resolved` follows the
compiler’s `ObjectShape.projection` through the exact instantiated
record members. It connects their spellings to logical ordinals, the
accumulated physical offset and the optional expansion of a final
fixed array. `Current.published` retrieves the source and the actual
window emitted by a successful instruction. `Published.read` returns
precisely the child selected by the same path in the decoded parent.
`Published.write` stores a representable child with the same result
as replacing that child and storing the logical parent. `Focus.nested`
composes projections and `Focus.reused` covers a read through the same
descriptor after the store. `Focus.differentFields` and
`Focus.differentElements` establish commutation in the complete machine
memory for writes to sibling names or distinct projected array members.
-/
