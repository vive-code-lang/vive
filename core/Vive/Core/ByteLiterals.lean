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

/-- Reassign region indices after specialization as well as on the first check.
    Only the reference host needs the pool. Native workers embed the same data. -/
def intern (p : Checked) : Checked := Id.run do
  unless p.procs.any (fun proc => proc.decl.locals.any (·.byteLiteral.isSome)) do return p
  let mut data : Array (Array UInt8) := #[]
  let mut procs := #[]
  for proc in p.procs do
    if !proc.decl.locals.any (·.byteLiteral.isSome) then
      procs := procs.push proc
      continue
    let mut locals := #[]
    for slot in proc.decl.locals do
      if let some literal := slot.byteLiteral then
        let region := (data.findIdx? (· == literal.data)).getD data.size
        if region == data.size then data := data.push literal.data
        locals := locals.push { slot with byteSource := some (.literal { literal with region }) }
      else locals := locals.push slot
    procs := procs.push { proc with decl := { proc.decl with locals := locals.toList } }
  return { p with procs := procs.toList, byteData := data }

end Vive.Core.ByteLiterals
