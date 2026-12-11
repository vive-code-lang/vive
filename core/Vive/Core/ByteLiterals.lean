-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Core.IR.Program

namespace Vive.Core.ByteLiterals

/-- Each procedure shares a single local descriptor for identical bytes. -/
def bind (slots : Array Slot) (data : Array UInt8) (location : String) : String × Array Slot :=
  match slots.find? (fun s => s.byteLiteral.any (fun b => b.linked.isNone && b.data == data)) with
  | some slot => (slot.name, slots)
  | none =>
    let name := s!"(byte literal {slots.size})"
    (name, slots.push { name, ty := .bytes, live := true, location := some location,
                        byteSource := some (.literal { data }) })

abbrev Payload := Array UInt8
abbrev Pool := Array Payload

/-- Regions are numbered in declaration order. Equal bytes share a region
    even across linked workers. -/
@[inline] def Pool.register (pool : Pool) (bytes : Payload) : Nat × Pool :=
  let region := pool.idxOf bytes
  (region, if region == pool.size then pool.push bytes else pool)

@[inline] def internSlot (slot : Slot) : StateM Pool Slot := fun pool =>
  if let some literal := slot.byteLiteral then
    let (region, pool) := pool.register literal.data
    ({slot with byteSource := some (.literal {literal with region})}, pool)
  else (slot, pool)

@[inline] def internProc (proc : CheckedProc) : StateM Pool CheckedProc := do
  unless proc.decl.locals.any (·.byteLiteral.isSome) do return proc
  let locals ← proc.decl.locals.mapM internSlot
  return {proc with decl := {proc.decl with locals}}

/-- Reassign region indices after specialization as well as on the first check.
    Only the reference host needs the pool. Native workers embed the same data. -/
def intern (p : Checked) : Checked :=
  if p.procs.any (fun proc => proc.decl.locals.any (·.byteLiteral.isSome)) then
    let (procs, pool) := (p.procs.mapM internProc).run #[]
    {p with procs, byteData := pool}
  else p

end Vive.Core.ByteLiterals
