-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Worker

namespace Vive.Core.Reference.Interleaving

@[simp] theorem tokens_append (a b : Row) : tokens (a ++ b) = tokens a ++ tokens b := by
  simp [tokens_toList,List.filterMap_append]

theorem Conserves.replace (whole : Conserves input before) (same : (tokens after).Perm (tokens before)) :
    Conserves input after :=
  ⟨same.trans whole.1,same.nodup_iff.mpr whole.2⟩

theorem Conserves.suspend (partition : Conserves input (child ++ parked)) (held : Conserves child current) :
    Conserves input (current ++ parked) := by
  apply partition.replace
  simpa only [tokens_append] using held.1.append_right (tokens parked)

theorem Conserves.joining (partition : Conserves input (a ++ b ++ parked))
    (left : Conserves a running) (right : Conserves b sibling) :
    Conserves input (running ++ sibling ++ parked) := by
  apply partition.replace
  simpa only [tokens_append] using (left.1.append right.1).append_right (tokens parked)

/-- A delegated permission exists in the parent and belongs to a token
    held by a mutable formal of the child. -/
theorem Scope.delegated {parent : Scope} {name : String} (grant : (parent.child name q given).grants[k]! = .bytes k true n) :
    parent.grants[k]! = .bytes k true n ∧ k ∈ tokens given := by
  have inside : k < (parent.child name q given).grants.size := by
    by_cases h : k < (parent.child name q given).grants.size
    · exact h
    · rw [getElem!_neg (parent.child name q given).grants k h] at grant; contradiction
  rw [getElem!_pos (parent.child name q given).grants k inside] at grant
  simp only [Scope.child,Array.getElem_ofFn] at grant
  split at grant <;> try contradiction
  rename_i permitted
  rw [getElem!_pos parent.grants k (by simpa [Scope.child] using inside)]
  refine ⟨grant,?_⟩
  obtain ⟨⟨s,cell⟩,pair,tok⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp permitted)
  split at tok <;> try contradiction
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp pair
  obtain ⟨bound,atPos⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.getElem_zip] at atPos
  cases atPos
  rw [tokens_toList]
  exact List.mem_filterMap.mpr ⟨_,List.getElem_mem _,tok⟩

def Inherits (parent child : Scope) := ∀ (k : Nat) {n}, child.grants[k]! = .bytes k true n → parent.grants[k]! = .bytes k true n

theorem Inherits.child : Inherits parent (parent.child name q row) := fun _ _ h => (Scope.delegated h).1

/-- Distinct descriptors need disjoint bytes precisely when one owns
    write access. It is enough to establish this once at the root. -/
structure Separated (sizes : Widths) (grants : Row) (args : Slots) : Prop where
  width : ∀ {i n : Nat}, grants[i]! = .bytes i true n → sizes i = n
  disjoint : ∀ (i j : Nat) {n} x y, i ≠ j → grants[i]! = .bytes i true n →
    args[i]! = some (.byteView x) → args[j]! = some (.byteView y) →
    ∀ r pos, covers (extent n x) r pos → ¬covers (extent (sizes j) y) r pos

theorem Separated.child {k : Scope} (ok : Separated sizes k.grants args) (inherit : Inherits k branch) :
    Separated sizes branch.grants args :=
  ⟨fun grant => ok.width (inherit _ grant),fun i j _ x y neq grant => ok.disjoint i j x y neq (inherit i grant)⟩

theorem Inherits.writes {child : Scope} (allowed : Inherits parent child) (v : writes child.grants args i j) :
    writes parent.grants args i j := by
  obtain ⟨k,n,b,grant,src,atByte⟩ := v
  exact ⟨k,n,b,allowed k grant,src,atByte⟩

def Untouched (sizes : Widths) (origins : List Nat) (args : Slots) (before after : Memory) : Prop :=
  ∀ k ∈ origins, ∀ v, args[k]! = some (.byteView v) →
    ∀ r i, covers (extent (sizes k) v) r i → after.regions[r]!.data[i]? = before.regions[r]!.data[i]?

theorem Separated.others {parent : Scope} (safe : Separated sizes parent.grants args)
    (change : Confined (writes (parent.child name q input).grants args) before after)
    (others : ∀ i ∈ tokens input, ∀ j ∈ siblings, i ≠ j) :
    Untouched sizes siblings args before after := by
  intro j member v held r pos byte
  apply change.outside
  rintro ⟨i,_,x,permission,hx,access⟩
  obtain ⟨authorised,inChild⟩ := Scope.delegated permission
  exact safe.disjoint i j x v (others _ inChild _ member) authorised hx held r pos access byte

end Vive.Core.Reference.Interleaving
