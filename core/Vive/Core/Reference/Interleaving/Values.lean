-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Operands

namespace Vive.Core.Reference.Interleaving

inductive Scalar where
  | word | octet
  deriving DecidableEq, Repr, Hashable, Inhabited

def Scalar.accepts : Scalar → Value → Prop
  | .word, .word _ | .octet, .octet _ => True
  | _, _ => False

/-- Shape of an immutable target along a selected path, outermost field first. -/
def Scalar.shaped (k : Scalar) : List Nat → Value → Prop
  | [], v => k.accepts v
  | j :: rest, .record xs => ∃ x, xs[j]? = some x ∧ k.shaped rest x
  | _ :: _, _ => False

abbrev Fields := List (List Nat × Scalar)

def Fields.accepts (fields : Fields) (x : Value) : Prop :=
  ∀ path k, fields.lookup path = some k → k.shaped path.reverse x

namespace Entry

inductive Data where
  | scalar (k : Scalar)
  | product (ks : List Scalar)
  deriving DecidableEq, Inhabited

inductive Values : List Scalar → List Value → Prop where
  | nil : Values [] []
  | cons (head : k.accepts v) (tail : Values ks vs) : Values (k :: ks) (v :: vs)

def Data.accepts : Data → Value → Prop
  | .scalar k, x => k.accepts x
  | .product ks, .record vs => Values ks vs
  | _, _ => False

def Data.field : Data → List Nat → Option Scalar
  | .scalar k, [] => some k
  | .product ks, [i] => ks[i]?
  | _, _ => none

theorem Values.select {i : Nat} (vs : Values ks xs) (atIndex : ks[i]? = some k) :
    ∃ v, xs[i]? = some v ∧ Scalar.accepts k v := by
  induction vs generalizing i with
  | nil => simp at atIndex
  | cons first _ ih =>
    cases i with
    | zero => cases atIndex; exact ⟨_,rfl,first⟩
    | succ i => exact ih atIndex

theorem Data.fields {fs : Fields} {d : Data} (valid : d.accepts x)
    (paths : ∀ f ∈ fs, d.field f.1 = some f.2) : Fields.accepts fs x := by
  intro path k read
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp read
  have ty := paths (path,k) (by simp)
  change d.field path = some k at ty
  unfold field at ty
  split at ty
  · cases ty; exact valid
  · cases x <;> try contradiction
    exact Values.select valid ty
  · contradiction

def Data.readable : Data → Fields
  | .scalar k => [([],k)]
  | .product ks => ks.zipIdx.map fun (k,i) => ([i],k)

theorem Data.canRead {d : Data} (good : d.accepts x) : Fields.accepts d.readable x := by
  apply Data.fields good
  intro f member
  cases d with
  | scalar => cases List.mem_singleton.mp member; rfl
  | product ks =>
    obtain ⟨⟨k,i⟩,atIndex,rfl⟩ := List.mem_map.mp member
    exact List.mem_zipIdx_iff_getElem?.mp atIndex

theorem Values.release (items : Values ks vs) : Reference.release (.record vs) m = m := by
  rw [Reference.release]
  induction items with
  | nil => rfl
  | @cons _ _ k v first rest ih =>
    simp only [List.foldr_cons,ih]
    cases k <;> cases v <;> first | contradiction | simp [Reference.release]

theorem target (via : Bool) (h : liveAt s i = .ok (if via then .reference x else x)) :
    readPlace s i ⟨via,[]⟩ = .ok x := by
  unfold readPlace
  change ((do let v ← liveAt s i; _) >>= _) = _
  cases via <;> simp [h,bind,Except.bind,pure,Except.pure] <;> rfl

theorem Values.collect {types : Nat → Option Scalar} {xs : List Nat} (valid : xs.mapM types = some ks)
    (read : ∀ i k, types i = some k → ∃ x, liveAt s i = .ok x ∧ k.accepts x) :
    ∃ vs, xs.mapM (liveAt s) = .ok vs ∧ Values ks vs := by
  induction xs generalizing ks with
  | nil => cases valid; exact ⟨[],rfl,.nil⟩
  | cons i xs ih =>
    simp only [List.mapM_cons,bind,Option.bind] at valid
    split at valid <;> try contradiction
    rename_i k head
    dsimp only at valid
    split at valid <;> try contradiction
    rename_i rest tail
    cases valid
    obtain ⟨x,hx,typed⟩ := read i k head
    obtain ⟨vs,ran,ordered⟩ := ih tail
    exact ⟨x::vs,by simp [List.mapM_cons,hx,ran,bind,Except.bind,pure,Except.pure],.cons typed ordered⟩

end Entry
end Vive.Core.Reference.Interleaving
