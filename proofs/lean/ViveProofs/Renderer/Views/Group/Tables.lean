-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Products
import ViveProofs.Renderer.Views.Tables

/-! A checked scalar store acts on one caller slot. Its
    guard precedes both the expression and the store. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Core Reference Native ViewC.Group
open C.Views.Program (calculate)
open Interleaving (Addresses Confined)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions}
  {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

variable {g : C.Views.Guarded}

private theorem pinned {w : C.Views.Worker} (pins : Loans.Pinned w loc c)
    (fetch : w.fetch loc = some (.calculation (.guarded g))) (place : C.Views.word? w.vars g.dst = some i) :
    Loans.Pinned w g.finish (c.set! i (some (.word x))) := by
  constructor
  intro k home v src
  have ki : k < c.size := by simpa using (Array.getElem?_eq_some_iff.mp src).1
  have ik : i ≠ k := by rintro rfl; simp [ki] at src
  have seen : c[k]? = some (some (.loan (some home) v)) := by simpa [ik] using src
  apply Loans.carry fetch (.head _) (pins.bound seen)
  intro safe
  simp [C.Views.Loans.touched,C.Views.Calculation.touched,(wide place).1] at safe
  simp [safe]

inductive GuardResult (vars : C.Views.Vars) (s : Reference.Slots) (m : Memory) (c : C.Views.Slots)
    (i : Nat) (g : C.Views.Guarded) : Effect → Prop where
  | refuse (hit : g.step vars c = some (g.refusal,c)) : GuardResult vars s m c i g ⟨false,s,m⟩
  | accept (x : UInt64) (hit : g.step vars c = some (g.finish,c.set! i (some (.word x)))) :
      GuardResult vars s m c i g ⟨true,s.set! i (some (.word x)),m⟩

theorem guardedStore (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (site : f.proc.code[pc]? = some (.step op yes no))
    (fetch : f.worker.fetch loc = some (.calculation (.guarded g)))
    (place : C.Views.word? f.worker.vars g.dst = some i)
    (dst : C.Views.Control.Attached f.worker g.finish yes) (fail : C.Views.Control.Attached f.worker g.refusal no)
    (good : atom op) (verified : ∀ out, runOp policy s m op = .ok out → GuardResult f.worker.vars s m c i g out) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Related im notes policy scope initial next (calculate (.guarded g) f.worker ⟨loc,c,m.regions⟩ ls) := by
  obtain ⟨_,ran,act⟩ := activeStep (m:=m) good typed (dispatch im typed) cur.typed site
  cases verified _ ran with
  | refuse step_ =>
    have edge : g.refusal ∈ (C.Views.Block.calculation (.guarded g)).targets := .tail _ (.head _)
    have next : Current im notes policy scope m f start no s c g.refusal :=
      ⟨cur.member,carryExtent cur.gates fetch edge rfl,cur.received,fail,act,.op cur.history site ran,
        Loans.stay fetch edge cur.pins,cur.normalized,cur.storage,cur.permits,cur.ordinals.more cur.live fetch edge rfl (fun _ _ => rfl) (.op site ran),cur.retain fetch edge rfl⟩
    refine ⟨_,Library.advance_step site ran,?_⟩
    rw [calculate,C.Views.Calculation.step,step_]
    exact .next next stack edits
  | accept x step_ =>
    let changed := s.set! i (some (.word x))
    let store := c.set! i (some (.word x))
    have next : Current im notes policy scope m f start yes changed store g.finish :=
      ⟨cur.member,carryExtent cur.gates fetch (.head _) rfl,cur.received,dst,act,.op cur.history site ran,pinned cur.pins fetch place,
        C.Views.Normalized.put cur.normalized (cur.storage.target place x),cur.storage.updated (number_bound (wide place).1) .word,
        fun r j h => cur.permits r j ((Effects.assign (m:=m) i x).permits r j h),cur.ordinals.more cur.live fetch (.head _) rfl (fun _ => Renderer.Views.Iteration.Keeps.write (number_bound (wide place).1)) (.op site ran),
        cur.keep fetch (.head _) rfl (Motion.changed (by simp [C.Views.Loans.touched,C.Views.Calculation.touched,(wide place).1]))⟩
    refine ⟨_,Library.advance_step site ran,?_⟩
    rw [calculate,C.Views.Calculation.step,step_]
    exact .next next stack edits

theorem subscripted (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (site : f.proc.code[pc]? = some (.step (.lookup i t) yes no))
    (fetch : f.worker.fetch loc = some (.calculation (.guarded g))) (spec : Indexes f.worker i t yes no g) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Related im notes policy scope initial next (calculate (.guarded g) f.worker ⟨loc,c,m.regions⟩ ls) := by
  apply guardedStore typed cur stack edits site fetch spec.1 spec.2.2.2.2.1 spec.2.2.2.2.2 rfl
  intro out raw
  obtain ⟨k,input,_⟩ := Result.bind_ok raw
  have step_ := Tables.read spec cur.storage input
  cases value_ : t.words[k.toNat]? <;>
    simp [runOp,input,value_,bind,Except.bind,pure,Except.pure] at raw <;>
    cases raw <;> rw [value_] at step_
  · exact .refuse step_
  · exact .accept _ step_

end ViveProofs.Renderer.Views.Group
