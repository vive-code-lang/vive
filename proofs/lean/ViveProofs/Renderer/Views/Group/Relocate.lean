-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Occupancy
import ViveProofs.Renderer.Views.Relocate.Installed

/-! The selected activation supplies a live descriptor and the three
    cursor values. On the fast edge both spans fit; the ordinary
    fallback and bulk transfer meet at the final byte store. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (advance ordinary openRelocation resolve)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)

theorem liveView (enc : Encodes d v) (back : Backed mem v) (nz : 0 < d.len.toNat) :
    ∃ base, Relocate.Covered d base mem.regions := by
  have len := enc.length
  have live := back.nonempty (show 0 < v.length by omega)
  have data := enc.location.resolve_right (by omega)
  obtain ⟨_,_,n,rfl⟩ := enc.stored
  change d.len.toNat = n at len
  exact ⟨_,data,fun i hi => ⟨live.1,Nat.lt_of_lt_of_le (Nat.add_lt_add_left (show i < n by omega) _) live.2.1⟩⟩

include typed cur in
theorem suppliedCursors (site : f.proc.code[pc]? = some (.step (.cmp .eq (.reg i) z) y n)) (ok : Relocation f plan i) :
    ∃ j, Relocate.Inputs ok.route j cs ∧ (C.Views.Relocate.Room j → 0 < j.laps.toNat → ∃ base, Relocate.Covered j.view base m.regions) := by
  obtain ⟨useView,useCount,useRead,useWrite⟩ :=
    ok.supplies pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp site).1) (by simp [cursorSite,site])
  obtain ⟨d,v,get,_,enc,ready⟩ := presentView typed cur useView
  obtain ⟨left,ln⟩ := presentWord typed cur useCount (ok.route.word .laps)
  obtain ⟨a,read⟩ := presentWord typed cur useRead (ok.route.word .read)
  obtain ⟨b,write⟩ := presentWord typed cur useWrite (ok.route.word .write)
  let j : C.Views.Relocate.Job := ⟨d,a,b,left,plan.down⟩
  refine ⟨j,⟨get,read,write,ln,cur.storage.size,rfl⟩,?_⟩
  intro room pos_
  have pos := Relocate.within room.src pos_
  apply liveView enc ready
  change 0 < j.view.len.toNat
  omega

include typed cur in
private theorem capturedCursors (site : f.proc.code[pc]? = some (.step (.cmp .eq (.reg i) z) y n)) (ok : Relocation f plan i) :
    ∃ j, Relocate.Inputs ok.route j cs ∧ (j.test plan.minimum → ∃ base, Relocate.Covered j.view base m.regions) := by
  obtain ⟨j,inputs,live⟩ := suppliedCursors typed cur site ok
  refine ⟨j,inputs,?_⟩
  intro go
  obtain ⟨_,room,positive⟩ := Relocate.takes.mp go
  exact live room (by omega)

include typed cur in
theorem relocationLinked (site : f.proc.code[pc]? = some (.step (.cmp .eq (.reg i) z) y n)) (ok : Relocation f plan i)
    (rt : Relocate.Runtime header clang) (initial : Renderer.Copying.Allocations.Mirror bases m.regions flat) :
    ∃ j, plan.capture f.worker.vars cs = some j ∧ Relocate.Performs rt h f.worker plan j cs m.regions bases flat := by
  obtain ⟨job,inputs,live⟩ := capturedCursors typed cur site ok
  exact ⟨job,inputs.capture,Relocate.performs rt inputs initial live⟩

include typed cur in
theorem relocate (site : f.proc.code[pc]? = some (.step (.cmp .eq (.reg i) z) y n)) (ok : Relocation f plan i) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨plan.fallback,cs,m.regions⟩ ls)
      (openRelocation (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable plan) := by
  obtain ⟨j,holds,covered⟩ := capturedCursors typed cur site ok
  rw [openRelocation,holds.capture]
  by_cases take : j.test plan.minimum
  · obtain ⟨base,live⟩ := covered take
    obtain ⟨target,finish,seq⟩ := Relocate.replay (ks:=ls) (find:=resolve unit.definitions) holds take live
    simp only [take,↓reduceIte,finish]
    have shape := ok.route.row .test
    have left := seq.rest
    change f.worker.fetch plan.fallback = some _ at shape
    rw [advance,shape] at left
    exact .fused left
  · simp only [take,Bool.false_eq_true,↓reduceIte]
    exact .standard .same

end ViveProofs.Renderer.Views.Group
