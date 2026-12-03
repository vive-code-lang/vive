-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Access
import Vive.Core.Native.ViewC.Group.Dispatch
import Vive.Core.Optimize.BitDemand.Audit

/-! Recover the byte footprints from the parsed C workers and validate
    their uses over the corresponding source graph. Each concrete
    variant is checked against the selected plan at its own labels. -/
namespace Vive.Core.Native.ViewC.Group
open BitDemand.Flow (Reads Certificate)

inductive Fields (p : Checked) (root : String) where
  | entire
  | chosen (pick : Reads) (valid : Nonempty (Certificate p root pick))

def Fields.read : Fields p root → Reads
  | .entire => BitDemand.Flow.whole
  | .chosen pick _ => pick

private def plans (all : List (Member p texts)) : Result (Std.HashMap String BitDemand.Plan) := do
  let mut map_ := {}
  for f in all do
    for (ins,pc) in f.proc.code.toList.zipIdx do
      let .step (.byteLoad _ _ _ layout) .. := ins | continue
      let some (.packed t) := f.worker.fetch (C.label pc) | continue
      if t.layout == layout && t.displacement == 0 && t.shift == 0 then continue
      if room : t.displacement + t.layout.bytes ≤ layout.bytes then
        let read : BitDemand.Footprint := ⟨layout,t.layout,t.displacement,t.shift,room⟩
        let key := f.proc.decl.name
        let old := map_.getD key {}
        map_ := map_.insert key {old with windows := old.windows.insert pc read}
      else throw s!"{f.key.1}:{pc}: field exceeds logical extent"
  return map_

def fields (p : Checked) (root : String) (all : List (Member p texts)) : Result (Fields p root) := do
  let plans ← plans all
  if plans.isEmpty then return .entire
  let pick := BitDemand.Flow.selected plans
  let some cert := BitDemand.Flow.audit p root pick | throw "unproved bits after shortened read"
  return .chosen pick ⟨cert⟩

abbrev permittedRead (take : Reads) (f : Member p texts) (a : AccessPlan p root f.proc) (pc : Nat) (loc : String)
    (dst src : Nat) (index : Arg) (l : ByteLayout) (y n : Nat) (t : C.Views.Packed) :=
  ∃ bounds, selectedField (take f.proc.decl.name pc l) bounds f.worker.vars dst src index l y n t ∧
    (bounds = false → a.positionAt pc (.byteLoad dst src index l) (f.under loc))

end Vive.Core.Native.ViewC.Group
