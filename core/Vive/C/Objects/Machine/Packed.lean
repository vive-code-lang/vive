-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.State
import Vive.C.Views.Packed.Memory

namespace Vive.C.Objects.Machine
def ptr (v : View) : Views.Descriptor := ⟨some ⟨v.region,v.start.toNat⟩,v.length⟩

/-- Evaluate a complete packed statement in a heterogeneous object
    worker. Locals in the inner scope shadow outer names, and the
    pointer designates the allocation shared by the worker stack. -/
def packed (host : ByteIO.Host) (vs : Vars) (s : Slots) (m : Memory) (t : Views.Packed) : Option Frame := do
  let get := lookup vs s
  let offset ← Views.value get t.index
  let arg ← t.arg get offset
  match ← Views.Packed.failure t.refusal (Views.Packed.locals get offset arg) with
  | some label => return ⟨label,s,m⟩
  | none =>
    let view := ptr (← descriptor vs s t.view)
    match t.action with
    | .load dst =>
      let n ← Views.Packed.load host view m offset t.displacement t.layout
      return ⟨t.success,← put vs s dst (n <<< t.shift.toUInt64).toNat,m⟩
    | .store _ =>
      guard (kind vs t.view == some "vv_mutbytes")
      return ⟨t.success,s,← Views.Packed.store host view m offset t.displacement t.layout (← arg)⟩

end Vive.C.Objects.Machine
