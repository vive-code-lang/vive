# Full-word checked arithmetic and exact tool values

Candidate selected after indexed captures at `abab1ab8e`. No widened Surface
numeric implementation is included in this note. The [independent contract](../../surface/tests/numeric/full-word/CONTRACT.md)
connects it to the next Surface milestone; Core implementation stays unchanged.

Core already supplies low/high word multiplication, unsigned comparison and
ordinary wrapping word arithmetic. Inspected sources at reviewed Core revision
`48ee9ea173ce7321427f14081b182f074b37d02d`:

- [word operations](../../core/Vive/Core/IR/Word.lean) and [admission](../../core/Vive/Core/Check/WordOpcodes.lean);
- [Reference primitives](../../core/Vive/Core/Reference/Primitive.lean);
- [product reconstruction model](../../core/Vive/Core/WordProductBounds.lean);
- [adjacent-product optimization](../../core/Vive/Core/Optimize/WordProducts.lean);
- [C renderer](../../core/Vive/C/Word.lean) and [runtime product](../../core/runtime/vive_core.h).

The candidate can check carry after addition and require mulhi=0 after an adjacent
low/high product, then apply the existing named-domain guard. Declared operand
bounds can prove no transport overflow in current u32 cases, preserving their
lowering. This is an implementation direction, not a new native proof or measured
speed/size improvement. The runtime's native 128-bit and portable limb products
need separate actual controls; unchecked low-word multiplication is insufficient.

Widening also exposes a tooling boundary. [RFC8259 section6](https://www.rfc-editor.org/info/rfc8259/)
identifies the interoperable integer interval around 2^53; arbitrary JSON parsers
need not preserve larger numbers exactly. [ProtoJSON's integer-string rationale](https://protobuf.dev/programming-guides/json/#strings-for-int64)
uses decimal strings to avoid this loss. Vive's selected candidate preserves small
numeric wire values and represents larger values as canonical decimal strings,
before fingerprinting. This is a Vive-specific compatibility choice, not adoption
of ProtoJSON's complete format or parser coercions. Actual JavaScript/API/editor/
CLI controls must precede a claim of supported wide tool values.

Keep named numeric range separate from count-loop, adapter and storage budgets.
Full-word domains do not establish valid physical extents or purity. Broader
lexical host views, signed/exact integers, default representation and complete
agent-task costs remain separate design work.

The later [bounded qualification](../../surface/tests/numeric/full-word/README.md)
now passes actual Source/Core/Reference/native/portable and public tool gates.
This is evidence for the stated finite corpus, not a new native theorem or
performance result. The original numeric/transport and profile-limit distinctions
remain in force.
