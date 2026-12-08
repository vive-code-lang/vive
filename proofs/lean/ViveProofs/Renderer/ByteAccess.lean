-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Demand
import ViveProofs.Renderer.ByteAccess.Parsing
import ViveProofs.Renderer.ByteAccess.Reparse

/-!
# Guarded byte access in emitted C

`read_instruction` and `write_instruction` derive the complete
C condition, transfer and continuation labels from the generic
instruction emitter. The supplied operand spellings represent the
reference descriptor, index, destination and stored word. Packed
transfers parse both emitted conditional-compilation arms.

`load` and `store` prove the exact reference effect at these operands,
including short ranges, unrepresentable literal ends and oversized
values. Active omitted checks must be justified. The range must be
backed, its length representable, and loads use the complete field.
Stores require an external region. The machine model assumes ordinary
byte storage and the indicated host macro behavior. `inspected` or `closed` justify the omitted
checks from a prepared worker and a reachable reference state.

`Demand.justified` allows a narrower read selected by the production
window algorithm for a supplied mask. Its observable result and
refusal coincide with the full read under that mask.

`Parsing.parse_iff` recovers the operands of a direct u8 transfer
from the scalar C token stream. Its guards use those same operands.
`Parsing.Parsed.branch` interprets the C expressions under a scalar
lookup, and `Parsing.Parsed.reads` and `Parsing.writes` yield the
reference effect for a corresponding byte view.

`Reparse.read/write` establish this readback for every emitted generic
u8 block with an original cursor. `Reparse.load/store` recover the
original homes and equate the reparsed action, status and control label
with the reference transition at a justified site.
-/
namespace ViveProofs.Renderer.ByteAccess
open Vive.Core

open Reference
open Native (Emitter)
open Renderer.Statement (plain)

theorem Justified.reads {e : Emitter} (reach : Justified e.toProcedure pc body s)
    (made : Native.Instructions.emitOp e plans pc (.byteLoad dst src idx l) yes no body none fp win = .ok stmt)
    (full : e.toProcedure.readField pc l = .full l) (len : input.length.toNat = view.length)
    (base : readByteView s src = .ok view) (backed : CopyBytes.Backed m view)
    (position : readArg s idx = .ok input.pos) :
    Reads e dst src (index e pc (.byteLoad dst src idx l) idx body none) l yes no (plain uses stmt) policy s m view input :=
  load made full len base backed position (reach.guard rfl len base position)

theorem Justified.writes {e : Emitter} (reach : Justified e.toProcedure pc body s)
    (made : Native.Instructions.emitOp e plans pc (.byteStore dst idx val l) yes no body none fp win = .ok stmt)
    (len : input.length.toNat = view.length) (base : readByteView s dst = .ok view) (backed : CopyBytes.Backed m view)
    (position : readArg s idx = .ok input.pos) (word : readArg s val = .ok input.value) (external : view.external) :
    Writes e dst (index e pc (.byteStore dst idx val l) idx body none) val l yes no (plain uses stmt) policy s m view input :=
  store made len base backed position word (reach.guard rfl len base position) (reach.size word) external

end ViveProofs.Renderer.ByteAccess
