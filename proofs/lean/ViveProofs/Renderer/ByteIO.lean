-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteIO.Memory

/-!
# Packed byte elements in generated C

For all eleven declared layouts and any supplied address expression,
`parse_read` and `parse_write` recover the lane offsets, unsigned
shift counts and optional typed memcpy from the actual emitted C
lines. `load` and `store` relate their execution to the reference
operation at a backed, in-bounds field, with a representable stored
value. Host selection models the runtime order macros, width-specific
unsigned object representations and byte-swap builtins. The address
expression is assumed to designate the same ordinary byte storage.
-/
