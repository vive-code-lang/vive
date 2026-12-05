-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Concrete
import ViveProofs.Packages.Symbol.Label
import ViveProofs.Packages.Symbol.Descriptor

/-! VC-012/017. Native object symbols encode the selected source
    origin, declaration name, type descriptors and provider identities. -/
namespace ViveProofs.Packages.Symbol
open Vive.Core.Naming
open Vive.Core Vive.Compiler.Package

private theorem samePrefix (stem x y : String) : stem ++ x = stem ++ y ↔ x = y := by
  constructor
  · intro same
    have eq : stem.toList ++ x.toList = stem.toList ++ y.toList := congrArg String.toList same
    exact congrArg String.mk (List.append_cancel_left eq)
  · intro e; rw [e]

/-- Equality of private key names recovers both the operation and type. -/
theorem keySymbol_inj {a b : Keys.Kind} {t u : Ty}
    (same : KeyLower.keySymbol entry a t = KeyLower.keySymbol entry b u) : a = b ∧ t = u := by
  simp only [KeyLower.keySymbol, samePrefix, Wire.Component.sequence, List.cons.injEq, and_true] at same
  obtain ⟨kinds,types⟩ := same
  refine ⟨?_,Encoding.typeLabel_inj types⟩
  cases a <;> cases b <;> first | rfl | contradiction

variable {records other : List Record} {p q : CheckedProc} {i j : ProcInstance} {a b : List String}

def owner (p : CheckedProc) := p.decl.linkageOrigin.getD p.decl.origin

def components (records : List Record) (i : ProcInstance) (providers : List String) :=
  i.types.flatMap (typeComponents records) ++ providers

theorem exact_iff : workerSymbol records p i a = workerSymbol other q j b ↔
    owner p = owner q ∧ i.name = j.name ∧ components records i a = components other j b := by
  unfold workerSymbol owner components
  dsimp only
  rw [samePrefix,Wire.Component.sequence]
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
    (eq : left.flatMap (typeComponents records) ++ a = right.flatMap (typeComponents other) ++ b) :
    left = right ∧ a = b ∧ Agreement records other (left.flatMap nominals) := by
  induction left generalizing right with
  | nil =>
    have empty : right = [] := by
      rcases frame with len|given
      · exact List.length_eq_zero_iff.mp len.symm
      exact last given.1 eq
    subst right; exact ⟨rfl,eq,by simp [Agreement]⟩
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
      obtain ⟨record,tail⟩ := boundary.mp (List.cons.inj eq).2
      obtain ⟨xs,ys,rest⟩ := ih us frame tail
      refine ⟨by rw [xs],ys,?_⟩
      intro n m
      rw [List.flatMap_cons,List.mem_append] at m
      exact m.elim (record _) (rest _)

private theorem framed (frame : i.types.length = j.types.length ∨ ProviderNames a ∧ ProviderNames b) :
    workerSymbol records p i a = workerSymbol other q j b ↔
      owner p = owner q ∧ i = j ∧ a = b ∧ Agreement records other (Sources i) := by
  rw [exact_iff]
  constructor
  · rintro ⟨org,id,data⟩
    obtain ⟨tys,prov,descs⟩ := parse _ _ frame data
    exact ⟨org,by cases i; cases j; simp_all,prov,descs⟩
  · rintro ⟨org,rfl,rfl,known⟩
    exact ⟨org,rfl,congrArg (· ++ a) (agree known)⟩

/-- With a known type arity the provider payload may be arbitrary. -/
theorem typed (arity : i.types.length = j.types.length) :
    workerSymbol records p i a = workerSymbol other q j b ↔
      owner p = owner q ∧ i = j ∧ a = b ∧ Agreement records other (Sources i) :=
  framed (.inl arity)

/-- Generated providers have the reserved native prefix. The symbol
    recovers all nominal descriptors at all depths, even across
    independent compilation units and declaration arities. -/
theorem assigned (pa : ProviderNames a) (pb : ProviderNames b) :
    workerSymbol records p i a = workerSymbol other q j b ↔
      owner p = owner q ∧ i = j ∧ a = b ∧ Agreement records other (Sources i) :=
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
