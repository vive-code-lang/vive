-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Numeric.Operands
import ViveProofs.Renderer.Floating.Platform
import ViveProofs.Arithmetic.Floating.Policy

/-!
The value produced by a mixed-view C fragment implements its IEEE instruction under the reference encoding contract. Guard refusal keeps both frames intact.
-/

namespace ViveProofs.Renderer.Views.Numeric

open Vive Core Reference Native
open IEEE (Precision Raw)
open Vive.C.Views (Vars)
open Vive.C.Floating (Fragment)
open ViewC.Group (homes)
open ViewC.Numeric (inputType outputType carrier refusal)
open Arithmetic.Floating (WordAt FloatAt)
variable {vars : Vars} {m : Memory} {s : Slots} {c : Vive.C.Views.Slots} {p : Precision} {i : Nat}
  {locs : Locations}

inductive Action (host : Vive.C.Floating.Platform) (f : Fragment) (vars : Vars) (s : Slots) (c : Vive.C.Views.Slots) (m : Memory)
    (i : Nat) : Effect → Prop where
  | refuse (guard_ : f.branch.isSome) (run : Vive.C.Views.Numeric.compute f host vars c = some (refusal f,c)) :
      Action host f vars s c m i ⟨false,s,m⟩
  | assign (enc : Holds m v (.word n)) (put : Vive.C.Views.putWord vars c f.dst n = some (c.set! i (some (.word n))))
      (run : Vive.C.Views.Numeric.compute f host vars c = some (f.next,c.set! i (some (.word n)))) :
      Action host f vars s c m i ⟨true,s.set! i (some v),m⟩

variable {host : Vive.C.Floating.Platform}

theorem computes (model : Renderer.Floating.Contract host choose)
    (state : Storage vars.length m s c locs) [Named locs vars]
    (rule : ViewC.Numeric.matched vars i op f) (read : Arithmetic.Floating.Inputs s op pred) :
    ∃ v, choose pred v ∧ Action host f vars s c m i ⟨v.isSome,Arithmetic.Floating.write s i v,m⟩ := by
  obtain ⟨_,known,dest,capacity,_,term,branch,_⟩ := rule
  obtain ⟨ty,ok⟩ := result read
  obtain ⟨v,choice,eval⟩ := (inputs state read known).computes (no:=refusal f) model ok term
  refine ⟨v,choice,?_⟩
  rw [branch] at eval
  cases eval with
  | refuse redirected =>
    have guard_ : f.branch.isSome := by
      cases test : f.branch <;> simp [test,Vive.C.Floating.redirect] at *
    exact .refuse guard_ (by simp [Vive.C.Views.Numeric.compute,redirected])
  | @assign n v pass value_ enc =>
    obtain ⟨holds,number⟩ := stored (m:=m) ok enc
    have fits : Vive.C.Views.Fits vars i (Vive.C.Views.toWord n) := fun narrow => by
      rw [number]
      exact bounded read (model.allows choice) ok enc (capacity narrow)
    have put := state.boundedTarget dest fits
    exact .assign holds put (by simp [Vive.C.Views.Numeric.compute,pass,value_,put])

theorem permitted (model : Renderer.Floating.IEEEPlatform host)
    (state : Storage vars.length m s c locs) [Named locs vars]
    (rule : ViewC.Numeric.matched vars i op f) (read : Arithmetic.Floating.Inputs s op pred) :
    ∃ e, ScalarStep policy s m i op e ∧ Action host f vars s c m i e := by
  obtain ⟨v,choice,done⟩ := computes model.contract state rule read
  exact ⟨_,(Arithmetic.Floating.scalarStep_iff rule.1).mpr ⟨pred,v,read,choice,rfl⟩,done⟩

theorem execute (model : Renderer.Floating.Contract host Arithmetic.Floating.Prediction.reference)
    (state : Storage vars.length m s c locs) [Named locs vars]
    (rule : ViewC.Numeric.matched vars i op f) (logical : runOp policy s m (.scalar i op) = .ok effect) :
    Action host f vars s c m i effect := by
  obtain ⟨pred,v,read,ref,rfl⟩ := (Arithmetic.Floating.effect_iff rule.1).mp logical
  obtain ⟨val,seen,done⟩ := computes model state rule read
  cases Except.ok.inj ((read.result_iff.mpr seen).symm.trans (read.result_iff.mpr ref))
  exact done

/-- If this particular request has a determined result, the admitted
    IEEE implementation agrees bit for bit with the reference profile. -/
theorem determined (ok : Renderer.Floating.IEEEPlatform host) {f : Fragment}
    (value_ : f.rhs.determined (Vive.C.Views.lookup vars c)) :
    Vive.C.Views.Numeric.compute f host vars c = Vive.C.Views.Numeric.compute f Vive.C.Views.Numeric.reference vars c := by
  unfold Vive.C.Views.Numeric.compute
  simp only [ok.formula _ value_]
  rfl


end ViveProofs.Renderer.Views.Numeric
