-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Finite
import Vive.Core.Check.Growth

/-! Every method in a checked vtable has an admitted object or byte view at each slot. Lexical declarations distinguish vtables from C products. -/
namespace ViveProofs.Cost.NativeLayout

open Vive.Core Vive.Core.Native

open Result

def Separate (rs : List Record) := ∀ r ∈ rs, r.reprC → r.vtable = []

def referent : Ty → Ty
  | .ref e | .slice e | .view true e => e
  | t => t

def Object (rs : List Record) (t : Ty) := (ObjectShape.ofType rs t).isOk

def Boundary (rs : List Record) (t : Ty) := t.isByteView ∨ Object rs (referent t)

def Member (rs : List Record) (m : String × List (Ty × MethodMode)) := ∀ x ∈ m.2, Boundary rs x.1

def Methods (rs : List Record) (r : Record) := ∀ m ∈ r.vtable, Member rs m

def Interfaces (rs : List Record) := ∀ r ∈ rs, Methods rs r

private theorem admitted (ok : Check.methodSlot p rs member ty mode = .ok u) : Boundary rs ty := by
  by_cases bytes : ty.isByteView
  · exact .inl bytes
  apply Or.inr
  have shape {o} (h : ObjectShape.ofType rs (referent ty) = .ok o) : Object rs (referent ty) := by
    unfold Object; rw [h]; rfl
  unfold Check.methodSlot at ok
  simp only [bytes,Bool.false_eq_true,if_false] at ok
  repeat' first | exact shape (by assumption) | obtain ⟨_,_,ok⟩ := bind_ok ok | contradiction | split at ok

theorem declared (decl : Check.checkDeclarations p locals mode = .ok rs) : Interfaces rs := by
  obtain ⟨ordered,_,rest⟩ := bind_ok decl
  obtain ⟨_,validated,rest⟩ := bind_ok rest
  have eq_ : ordered = rs := by
    repeat' first | split at rest | obtain ⟨_,_,rest⟩ := bind_ok rest
    all_goals cases rest; rfl
  rw [←eq_]
  apply each (p:=Methods ordered) validated
  intro r _ _ step
  simp only [pure_bind] at step
  constructor
  · repeat' first | contradiction | obtain ⟨_,_,step⟩ := bind_ok step | split at step
    all_goals cases step;exact ⟨_,rfl⟩
  by_cases no : r.vtable = []
  · simp [Methods,no]
  have present : (!r.vtable.isEmpty) = true := by simpa using no
  simp only [present,if_true] at step
  cases e : r.allocator <;> simp only [e] at step
  all_goals first
    | obtain ⟨_,_,step⟩ := bind_ok step
    | split at step <;> try contradiction
      obtain ⟨_,_,step⟩ := bind_ok step
  all_goals
    obtain ⟨_,read,_⟩ := bind_ok step
    apply each (p:=Member ordered) read
    rintro ⟨name,slots⟩ _ _ step
    dsimp only at step
    split at step <;> try contradiction
    obtain ⟨_,read,step⟩ := bind_ok step
    cases step
    refine ⟨⟨_,rfl⟩,?_⟩
    apply each (p:=fun x : Ty × MethodMode => Boundary ordered x.1) read
    rintro ⟨ty,live⟩ _ _ step
    obtain ⟨_,checked,step⟩ := bind_ok step
    cases step
    refine ⟨⟨_,rfl⟩,?_⟩
    exact admitted checked

theorem checked (ok : check raw = .ok p) : Interfaces p.records := by
  obtain ⟨_,run,rfl⟩ := check_prepared ok
  obtain ⟨_,_,_,_,done⟩ := Admission.prepared_records run
  exact declared done

theorem rechecked {img : KeyLower.ConcreteImage} (ok : img.recheck = .ok p) : Interfaces p.records := by
  obtain ⟨_,run,rfl⟩ := img.recheck_prepared ok
  obtain ⟨_,_,_,_,done⟩ := Admission.prepared_records run
  exact declared done

end ViveProofs.Cost.NativeLayout
