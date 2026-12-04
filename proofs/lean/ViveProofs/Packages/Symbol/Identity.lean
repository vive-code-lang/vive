-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Symbol.Label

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

def ProviderNames (xs : List String) := ∀ x ∈ xs, Encoding.Provider x

private theorem last {ts : List Ty} (ready : ProviderNames a)
    (eq : a = ts.flatMap (typeComponents records) ++ b) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    have hit : typeLabel t ∈ a := by rw [eq]; exact List.mem_cons_self
    exact (Encoding.apart t (ready _ hit)).elim

private theorem parse (left right : List Ty) (frame : left.length = right.length ∨ ProviderNames a ∧ ProviderNames b)
    (eq : left.flatMap (typeComponents records) ++ a = right.flatMap (typeComponents records) ++ b) :
    left = right ∧ a = b := by
  induction left generalizing right with
  | nil =>
    have empty : right = [] := by
      rcases frame with len|given
      · exact List.length_eq_zero_iff.mp len.symm
      exact last given.1 eq
    subst right; exact ⟨rfl,eq⟩
  | cons t ts ih =>
    cases right with
    | nil =>
      rcases frame with len|given
      · cases len
      exact List.noConfusion (last given.2 eq.symm)
    | cons u us =>
      simp only [List.length_cons,Nat.succ.injEq] at frame
      simp only [List.flatMap_cons,List.append_assoc] at eq
      have same := Encoding.typeLabel_inj (List.cons.inj eq).1
      subst u
      have rest := List.append_cancel_left eq
      obtain ⟨xs,ys⟩ := ih us frame rest
      exact ⟨by rw [xs],ys⟩

private theorem framed (frame : i.types.length = j.types.length ∨ ProviderNames a ∧ ProviderNames b) :
    workerSymbol records p i a = workerSymbol records q j b ↔ owner p = owner q ∧ i = j ∧ a = b := by
  rw [exact_iff]
  constructor
  · rintro ⟨org,id,data⟩
    obtain ⟨tys,prov⟩ := parse _ _ frame data
    exact ⟨org,by cases i; cases j; simp_all,prov⟩
  · rintro ⟨org,rfl,rfl⟩; exact ⟨org,rfl,rfl⟩

/-- With a known type arity the provider payload may be arbitrary. -/
theorem typed (arity : i.types.length = j.types.length) :
    workerSymbol records p i a = workerSymbol records q j b ↔ owner p = owner q ∧ i = j ∧ a = b :=
  framed (.inl arity)

/-- Generated providers have the reserved native prefix. Under one
    record catalog the symbol therefore recovers the origin, instance
    and ordered providers even across different declaration arities. -/
theorem assigned (pa : ProviderNames a) (pb : ProviderNames b) :
    workerSymbol records p i a = workerSymbol records q j b ↔ owner p = owner q ∧ i = j ∧ a = b :=
  framed (.inr ⟨pa,pb⟩)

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
