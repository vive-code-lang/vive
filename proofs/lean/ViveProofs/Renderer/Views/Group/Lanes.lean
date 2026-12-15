-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Lanes.Execution
import ViveProofs.Renderer.Views.Lanes.Paired
import ViveProofs.Renderer.Views.Group.Occupancy
import Vive.Core.Native.ViewC.Lanes.Inputs

/-! Source occupancy supplies the objects used before the scalar
    header. A completed speculative batch replaces the exact
    internal path through the public worker's fallback labels. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (resolve ordinary openLanes)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)

include typed cur in
theorem readableView (ok : occupiedSlot f pc k .bytes) :
    ∃ d, C.Views.readView cs k = some d ∧ Lanes.Readable d m.regions := by
  obtain ⟨d,v,get,_,enc,back⟩ := presentView typed cur ok
  refine ⟨d,get,fun j ix => ?_⟩
  have valid : j.toNat < v.length := enc.length ▸ (UInt64.lt_iff_toNat_lt.mp ix)
  rw [enc.read (Backed.live back valid) valid]; rfl

include typed cur in
theorem stopWord (ok : ViewC.Lanes.readable f pc term) :
    ∃ x, Lanes.limit f.worker.vars cs term = some x := by
  cases term with
  | fixed k => exact ⟨k,rfl⟩
  | arg key =>
    cases pos : C.Views.word? f.worker.vars key with
    | none => simp [ViewC.Lanes.readable,pos] at ok
    | some j =>
      have fit : occupiedSlot f pc j .word := by simpa [ViewC.Lanes.readable,pos] using ok
      obtain ⟨x,read⟩ := presentWord typed cur fit pos
      exact ⟨x,by simp [Lanes.limit,pos,read]⟩

include typed cur in
private theorem replay (ok : ViewC.Lanes.Ready f pc loop_) :
    ∃ n out, loop_.replay f.worker cs m.regions = some (n,out) ∧
      Lanes.Tour (resolve unit.definitions) f.worker ls m.regions loop_ n cs out ∧
      C.Views.Program.advance (resolve unit.definitions) f.worker ⟨loop_.fallback,cs,m.regions⟩ ls =
        ordinary (resolve unit.definitions) f.worker ⟨loop_.fallback,cs,m.regions⟩ ls := by
  cases ok with
  | single eq shape input =>
    obtain ⟨a,view,ready⟩ := readableView typed cur input.1
    obtain ⟨x,got⟩ := presentWord typed cur input.2.1 shape.valid.1
    obtain ⟨limit,hi⟩ := stopWord typed cur input.2.2.1
    have state : Lanes.At shape.toLayout cs a x limit := ⟨cur.storage.physical,got,hi,view,by
      intro dest target
      have occupied := input.2.2.2 (by simp [target])
      exact Option.isSome_iff_exists.mpr (presentWord typed cur occupied (Lanes.ready shape.toLayout target).1)⟩
    obtain ⟨n,out,run_,pass⟩ := Lanes.run (get:=resolve unit.definitions) (ks:=ls) ready state
    exact ⟨_,out,by cases n <;> simp [C.Views.Lanes.Plan.replay,eq,run_],pass,Lanes.opens shape.steps⟩
  | counts eq shape input =>
    obtain ⟨a,view,ready⟩ := readableView typed cur input.1
    obtain ⟨x,got⟩ := presentWord typed cur input.2.1 (Lanes.Paired.wordAt shape.toLayout .cursor)
    obtain ⟨limit,hi⟩ := stopWord typed cur input.2.2.1
    let sum := fun j => (C.Views.readWord cs (shape.pos (.total j))).getD 0
    have state : Lanes.Paired.At shape.toLayout cs a x limit sum := ⟨cur.storage.physical,got,hi,view,by
      intro b
      obtain ⟨_,hit⟩ := presentWord typed cur (input.2.2.2 b (by simp)) (Lanes.Paired.wordAt shape.toLayout (.total b))
      simp [sum,hit]⟩
    obtain ⟨out,n,run_,pass⟩ := Lanes.Paired.run (get:=resolve unit.definitions) (ks:=ls) ready state
    exact ⟨n,out,by simp [C.Views.Lanes.Plan.replay,eq,run_],pass,Lanes.Paired.opens shape⟩

include typed cur in
theorem lanes (ok : ViewC.Lanes.Ready f pc loop_) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨loop_.fallback,cs,m.regions⟩ ls)
      (openLanes (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable loop_) := by
  obtain ⟨n,out,run_,pass,start⟩ := replay (ls:=ls) typed cur ok
  rw [openLanes,run_]
  cases n with
  | zero => exact .standard .same
  | succ n =>
    have trail := pass.rest
    rw [start] at trail
    exact .fused trail

end ViveProofs.Renderer.Views.Group
