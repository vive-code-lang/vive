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

/-- Hash the decoded bytes with FNV-1a. Table lookups compare whole payloads. -/
local instance : Hashable Payload where
  hash bytes := bytes.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

/-- Regions are numbered in declaration order. The index shares
    identical payloads across all workers in the linked program. -/
structure Regions where
  data : Pool := #[]
  first : Std.HashMap Payload Nat := {}

@[inline] def Regions.register (pool : Regions) (bytes : Payload) : Nat × Regions :=
  let (region, first) := pool.first.getThenInsertIfNew? bytes pool.data.size
  match region with
  | some i => (i, {pool with first})
  | none => (pool.data.size, ⟨pool.data.push bytes, first⟩)

@[inline] def internSlot (slot : Slot) : StateM Regions Slot := fun pool =>
  if let some literal := slot.byteLiteral then
    let (region, pool) := pool.register literal.data
    ({slot with byteSource := some (.literal {literal with region})}, pool)
  else (slot, pool)

@[inline] def internProc (proc : CheckedProc) : StateM Regions CheckedProc := do
  unless proc.decl.locals.any (·.byteLiteral.isSome) do return proc
  let locals ← proc.decl.locals.mapM internSlot
  return {proc with decl := {proc.decl with locals}}

/-- Reassign region indices after specialization as well as on the first check.
    Only the reference host needs the pool. Native workers embed the same data. -/
def intern (p : Checked) : Checked :=
  if p.procs.any (fun proc => proc.decl.locals.any (·.byteLiteral.isSome)) then
    let (procs, pool) := (p.procs.mapM internProc).run {}
    {p with procs, byteData := pool.data}
  else p

end Vive.Core.ByteLiterals
