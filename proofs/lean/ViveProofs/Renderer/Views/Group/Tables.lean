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

inductive StoreCode : C.Views.Calculation → C.Scalar.Place → String → String → Prop where
  | guarded {g : C.Views.Guarded} : StoreCode (.guarded g) g.dst g.finish g.refusal
  | checked {b : C.Views.Scoped.Body} : StoreCode (.checked b) b.dst b.code.next b.refusal

variable {cmd : C.Views.Calculation} {obj : C.Scalar.Place} {done bad : String}

private theorem StoreCode.pass (c : StoreCode cmd obj done bad) :
    done ∈ (C.Views.Block.calculation cmd).targets := by
  cases c <;> exact .head _

private theorem StoreCode.fail (c : StoreCode cmd obj done bad) :
    bad ∈ (C.Views.Block.calculation cmd).targets := by
  cases c <;> exact .tail _ (.head _)

private theorem StoreCode.passive (c : StoreCode cmd obj done bad) :
    C.Views.Motion.passive (.calculation cmd) := by
  cases c <;> rfl

theorem wordSlot (word : C.Views.word? vars obj = some i) : C.Views.scalar? vars obj = some i := by
  simp [(wide word).1]

private theorem pinned (code : StoreCode cmd obj done bad) {w : C.Views.Worker} (pins : Loans.Pinned w loc c)
    (fetch : w.fetch loc = some (.calculation cmd)) (place : C.Views.scalar? w.vars obj = some i) :
    Loans.Pinned w done (c.set! i (some (.word x))) := by
  constructor
  intro k home v src
  have ki : k < c.size := by simpa using (Array.getElem?_eq_some_iff.mp src).1
  have ik : i ≠ k := by rintro rfl; simp [ki] at src
  have seen : c[k]? = some (some (.loan (some home) v)) := by simpa [ik] using src
  apply Loans.carry fetch code.pass (pins.bound seen)
  intro safe
  cases code <;> simp [C.Views.Loans.touched,C.Views.Calculation.touched,place] at safe
  all_goals simp [safe]

private theorem normalized (h : C.Views.Normalized vars c) (fit : C.Views.Fits vars i x) :
    C.Views.Normalized vars (c.set! i (some (.word x))) := by
  intro j w got
  by_cases eq : i = j
  · subst j
    have hi : i < c.size := by simpa using (Array.getElem?_eq_some_iff.mp got).1
    simp [hi] at got
    cases got
    exact fit
  · exact h (by simpa [eq] using got)

inductive GuardResult (vars : C.Views.Vars) (s : Reference.Slots) (m : Memory) (c : C.Views.Slots)
    (i : Nat) (cmd : C.Views.Calculation) (done bad : String) : Effect → Prop where
  | refuse (hit : cmd.step vars c = some (bad,c)) : GuardResult vars s m c i cmd done bad ⟨false,s,m⟩
  | accept (x : UInt64) {v : Reference.Value} (fit : C.Views.Fits vars i x) (encoded : Holds m v (.word x))
      (hit : cmd.step vars c = some (done,c.set! i (some (.word x)))) :
      GuardResult vars s m c i cmd done bad ⟨true,s.set! i (some v),m⟩

theorem guardedStore (code : StoreCode cmd obj done bad) (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (site : f.proc.code[pc]? = some (.step op yes no))
    (fetch : f.worker.fetch loc = some (.calculation cmd))
    (place : C.Views.scalar? f.worker.vars obj = some i)
    (dst : C.Views.Control.Attached f.worker done yes) (fail : C.Views.Control.Attached f.worker bad no)
    (good : atom op) (verified : ∀ out, runOp policy s m op = .ok out → GuardResult f.worker.vars s m c i cmd done bad out) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Related im notes policy scope initial next (calculate cmd f.worker ⟨loc,c,m.regions⟩ ls) := by
  obtain ⟨_,ran,act⟩ := activeStep (m:=m) good typed (dispatch im typed) cur.typed site
  cases verified _ ran with
  | refuse step_ =>
    have edge : bad ∈ (C.Views.Block.calculation cmd).targets := code.fail
    have next : Current im notes policy scope m f start no s c bad :=
      ⟨cur.member,cur.gates,cur.received,fail,cur.trace.primitive site ran act,
        Loans.stay fetch edge cur.pins,cur.normalized,cur.storage,cur.permits,cur.ordinals.more cur.live fetch edge rfl (fun _ _ => rfl) (.op site ran),cur.retain fetch edge code.passive⟩
    refine ⟨_,Library.advance_step site ran,?_⟩
    rw [calculate,step_]
    exact .next next stack edits
  | @accept x v fit encoded step_ =>
    let changed := s.set! i (some v)
    let store := c.set! i (some (.word x))
    have next : Current im notes policy scope m f start yes changed store done :=
      ⟨cur.member,cur.gates,cur.received,dst,cur.trace.primitive site ran act,pinned code cur.pins fetch place,
        normalized cur.normalized fit,cur.storage.updated (scalar_bound place) encoded,
        fun r j h => cur.permits r j ((Effects.assign (m:=m) i x).permits r j h),cur.ordinals.more cur.live fetch code.pass rfl (fun _ => Renderer.Views.Iteration.Keeps.write (scalar_bound place)) (.op site ran),
        cur.keep fetch code.pass code.passive (Motion.changed (by cases code <;> simp [C.Views.Loans.touched,C.Views.Calculation.touched,place]))⟩
    refine ⟨_,Library.advance_step site ran,?_⟩
    rw [calculate,step_]
    exact .next next stack edits

theorem subscripted (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (site : f.proc.code[pc]? = some (.step (.lookup i t) yes no))
    (fetch : f.worker.fetch loc = some (.calculation (.guarded g))) (spec : Indexes f.worker i t yes no g) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Related im notes policy scope initial next (calculate (.guarded g) f.worker ⟨loc,c,m.regions⟩ ls) := by
  apply guardedStore .guarded typed cur stack edits site fetch (wordSlot spec.1) spec.2.2.2.2.1 spec.2.2.2.2.2 rfl
  intro out raw
  obtain ⟨k,input,_⟩ := Result.bind_ok raw
  have step_ := Tables.read spec cur.storage input
  cases value_ : t.words[k.toNat]? <;>
    simp [runOp,input,value_,bind,Except.bind,pure,Except.pure] at raw <;>
    cases raw <;> rw [value_] at step_
  · exact .refuse step_
  · exact .accept _ (by simp [C.Views.Fits,(wide spec.1).2]) .word step_

end ViveProofs.Renderer.Views.Group
