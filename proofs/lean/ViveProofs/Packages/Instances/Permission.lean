-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances.Restrictions
import ViveProofs.Packages.Resolution.Winner

/-! Selecting an implementation follows a registered method edge.
    Any exclusion reached by a particular tuple is therefore present
    in the name-level policy. -/
namespace ViveProofs.Packages.Instances
open Vive.Core Resolution

private theorem registered (hit : Stored b item) (sel : Selects item types i) :
    CallPolicy.Methods.Registered b i.name := by
  cases sel with
  | tuple => exact .inl ⟨_,lookup_mem hit⟩
  | receiver => exact .inr (.inl ⟨_,lookup_mem hit⟩)
  | family _ => exact .inr (.inr ⟨_,_,lookup_mem hit,rfl⟩)

theorem registered_edge {table : MethodTable}
    (offer : Stored (get table name) item) (pick : Selects item types i) :
    CallPolicy.Methods.Dispatch table name i.name := by
  cases found : table.lookup name
  · cases item <;> simp [Stored,Resolution.get,found] at offer
  simp only [Resolution.get,found,Option.getD_some] at offer
  exact ⟨_,lookup_mem found,registered offer pick⟩

theorem redirect {p : Checked} (select : p.selectMethod i = .ok j) :
    i = j ∨ ∃ k, CallPolicy.Methods.Dispatch p.methods i.name k ∧
      (j.name = k ∨ CallPolicy.Methods.Dispatch p.methods k j.name) := by
  rcases chosen (requested select) with same | route
  · exact .inl same.symm
  right
  cases route with
  | direct offer pick => exact ⟨_,registered_edge offer pick,.inl rfl⟩
  | through offer pick second => exact ⟨_,registered_edge offer pick,.inr (registered_edge second .tuple)⟩

theorem Edge.excluded (edge : Edge p i j) (bad : CallPolicy.Excludes policy p j.name) :
    policy.Excludes p i.name := by
  obtain ⟨_,⟨q,found,n,ts,invoked,rfl⟩,selected⟩ := edge
  have callee : policy.Excludes p n := by
    rcases redirect selected with same | dispatch
    · cases same
      exact bad
    obtain ⟨_,first,rfl|second⟩ := dispatch
    · exact .dispatch first bad
    exact .dispatch first (.dispatch second bad)
  rw [Checked.findProc?_eq] at found
  have hit := List.find?_some found
  have same : q.decl.name = i.name := eq_of_beq hit
  rw [←same]
  exact .caller (List.mem_of_find?_eq_some found) invoked callee

theorem Denied.excluded (bad : Denied p policy instances i) : policy.Excludes p i.name := by
  induction bad with
  | violation _ src =>
    obtain ⟨q,member,name,issue⟩ := src
    rw [←name]
    exact .violation member issue
  | caller _ edge _ ih => exact edge.excluded ih

/-- If the conservative name check admits a procedure, every instantiation
    is admitted by the tuple query, including requests outside the table. -/
theorem admits_instances {p : Checked} (issued : p.callRestrictions instances policy = .ok r)
    (ok : name ∉ r.blocked) (types : List Ty) : r.contains name types = false := by
  apply Bool.eq_false_iff.mpr
  intro denied
  have h := (contains_iff issued ⟨name,types⟩).mp denied
  apply ok
  apply (Checked.restrictions_exact issued).mpr
  split at h
  · exact h.excluded
  · exact h

end ViveProofs.Packages.Instances
