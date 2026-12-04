-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Unit

/-!
# Typed object operations in emitted C

`ObjectC.verify` checks every reachable object instruction in each
ordinary worker of the complete default lowering. `Captured` links
the parsed block at its generated label to the statement emitted
for the selected PC. `Issued.exec` gives its exact local effect.
`Vive.Compiler.Rendered.Objects.verify` checks the ordinary export
through the request's actual specialization and emission path.

`Covers.step` uses a C evaluator with the emitted translation unit,
symbol and label as its program input. `Vive.C.Objects.step` infers
the context from the C declarations, worker variables and statement.
For inline object arrays and records the registry reads the typedef
and its size, alignment and offsetof assertions for C and C++. The check
links their nested types to the declared shape. `Linked.projected`
recovers the same route through public C aliases, numeric fields and
array indices. A private array fill uses its declared element type
and count. `ViveProofs.Renderer.Objects.source` and `.asserted`
locate the relevant definitions and declarations in the complete
rendered C text.

`ObjectC.inspect?` reads the single statement issued by the selected
worker's production instruction renderer. The independent C reader
in `Vive.C.Objects` resolves lvalues, the paired operands of each
memcpy, widths, loop indices, restricted member tests and both jumps.
It compares the resulting symbolic program to the declared object
layout. A fixed array requires one symbolic loop at certification time.
`Body.expansion` proves its schedule for any array extent.

`Emission.exec` derives both the Reference effect and execution of the
tokenized statement under corresponding incoming operands. Its
`Matches` result gives the same status, branch and complete region
table. Published values describe a copied array, the exact descriptor
or the typed value represented by the temporary's initialized member
bytes. A rejection preserves the incoming slots and regions. Stores
copy exactly the declared scalar members and preserve every padding
byte. Projection validates the whole enclosing object. Source and
temporary padding can have arbitrary contents.

`Certificate.projected` relates publication by a parsed C projection
to a named field and its enclosing value. `Lens.reader` selects the
same member by its source field names and array ordinal. `Lens.write`
performs an exact logical replacement given a representable incoming
value, and `Lens.reused` reads it through the retained descriptor.
`Lens.sibling` and `Lens.commute` apply to any incoming carrier bits.
They preserve a sibling's decoded value and establish identical
allocation tables for either order of distinct member stores.

The target profile has 64-bit size_t and uintptr_t, little-endian
scalars, one-byte flags and two's-complement integers. The generated
declarations and standard header macros are active under the C
profile, and their layout assertions hold after compilation.
Exterior lvalues provide the stated inputs, with separate valid
storage for memcpy, stable source values during fill and the declared
type for each assigned object. The statement evaluator models a
single synchronous step. Headers, macros, C compilation, machine
execution and the physical ABI are assumptions at this boundary.

`absolute` characterizes the native view-opening test at any region
base. The Reference test uses a region-relative offset. An aligned
base and representable address extent ensure the same result for
every offset and count, including the retained pointer of an empty
view. Accesses through existing descriptors require a live extent
with a representable allocation length. Scalar materialization uses
the low bits of the declared integer or floating representation.
-/
