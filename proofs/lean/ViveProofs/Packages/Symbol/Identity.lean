-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Component
import Vive.Compiler.Package.ABI

/-! VC-012/017. Native object symbols encode the selected source
    origin, declaration name, type descriptors and provider identities. -/
namespace ViveProofs.Packages.Symbol
open Vive.Core Vive.Compiler.Package

variable {records other : List Record} {p q : CheckedProc} {i j : ProcInstance} {a b : List String}

def owner (p : CheckedProc) := p.decl.linkageOrigin.getD p.decl.origin

def components (records : List Record) (i : ProcInstance) (providers : List String) :=
  i.types.flatMap (typeComponents records) ++ providers

theorem exact_iff : workerSymbol records p i a = workerSymbol other q j b ↔
    owner p = owner q ∧ i.name = j.name ∧ components records i a = components other j b := by
  unfold workerSymbol owner components
  dsimp only
  have cancel (x y : String) : "vive_pkg_" ++ x = "vive_pkg_" ++ y ↔ x = y := by
    constructor
    · intro same
      have eq : "vive_pkg_".toList ++ x.toList = "vive_pkg_".toList ++ y.toList := congrArg String.toList same
      exact congrArg String.mk (List.append_cancel_left eq)
    · intro e; rw [e]
  rw [cancel,Wire.Component.sequence]
  simp only [List.cons.injEq]

theorem providers : workerSymbol records p i a = workerSymbol records p i b ↔ a = b := by
  rw [exact_iff]; simp [components]

theorem plain : workerSymbol records p ⟨n,[]⟩ = workerSymbol other q j b ↔
    owner p = owner q ∧ j = ⟨n,[]⟩ ∧ b = [] := by
  rw [exact_iff]
  cases j with
  | mk name types =>
    cases types <;> simp [components,typeComponents,and_assoc]
    exact fun _ _ => eq_comm

def Labels (xs ys : List Ty) := ∀ s ∈ xs, ∀ t ∈ ys, s.spelling = t.spelling → s = t

private theorem parse (left right : List Ty) (arity : left.length = right.length) (typed : Labels left right)
    (eq : left.flatMap (typeComponents records) ++ a = right.flatMap (typeComponents records) ++ b) :
    left = right ∧ a = b := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons t ts ih =>
    cases right with
    | nil => simp at arity
    | cons u us =>
      simp only [List.length_cons,Nat.succ.injEq] at arity
      simp only [List.flatMap_cons,List.append_assoc] at eq
      have label : t.spelling = u.spelling := (List.cons.inj eq).1
      have same := typed t List.mem_cons_self u List.mem_cons_self label
      subst u
      have rest := List.append_cancel_left eq
      obtain ⟨xs,ys⟩ := ih us arity (fun s m v k => typed s (List.mem_cons_of_mem _ m) v (List.mem_cons_of_mem _ k)) rest
      exact ⟨by rw [xs],ys⟩

/-- The names and payloads are unconditionally delimited. For a
    fixed record catalog and arity, unambiguous type spellings also
    recover the exact type arguments and provider vector. -/
theorem typed (arity : i.types.length = j.types.length) (names : Labels i.types j.types) :
    workerSymbol records p i a = workerSymbol records q j b ↔ owner p = owner q ∧ i = j ∧ a = b := by
  rw [exact_iff]
  constructor
  · rintro ⟨org,id,data⟩
    obtain ⟨tys,prov⟩ := parse _ _ arity names data
    exact ⟨org,by cases i; cases j; simp_all,prov⟩
  · rintro ⟨org,rfl,rfl⟩; exact ⟨org,rfl,rfl⟩

theorem kinds (eq : workerSymbol records p i (if i.types.isEmpty then [] else a) =
    workerSymbol other q j (if j.types.isEmpty then [] else b)) :
    i.name = j.name ∧ i.types.isEmpty = j.types.isEmpty := by
  obtain ⟨_,name,parts⟩ := exact_iff.mp eq
  refine ⟨name,?_⟩
  unfold components at parts
  cases x : i.types <;> cases y : j.types <;> simp [x,y,typeComponents] at *

theorem emitted : (workerSymbol records p i a).toList.head? = some 'v' := by
  unfold workerSymbol; rfl

end ViveProofs.Packages.Symbol
