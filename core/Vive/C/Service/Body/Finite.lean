-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
/-! Executable equality for finite inputs and for the concrete sparse
maps representing storage. Equal maps here have identical buckets,
which suffices when collapsing repeated states in a schedule search. -/
namespace Vive.C.Service.Body
open Std.DHashMap.Internal

/-- Immutable worker states often share the same value. Use structural
    equality only when their pointers differ. -/
@[inline] def sharedEq [DecidableEq α] : DecidableEq α :=
  fun a b => withPtrEqDecEq a b fun _ => inferInstance

private def bucketEq [DecidableEq β] (a b : AssocList Nat (fun _ => β)) : Decidable (a=b) :=
  match a,b with
  | .nil,.nil => isTrue rfl
  | .nil,.cons .. | .cons ..,.nil => isFalse (by intro h; cases h)
  | .cons k x rest,.cons k' x' rest' =>
    letI : Decidable (rest = rest') := bucketEq rest rest'
    decidable_of_iff (k=k' ∧ x=x' ∧ rest=rest') (by simp)

private instance [DecidableEq β] : DecidableEq (AssocList Nat (fun _ => β)) := bucketEq

scoped instance [DecidableEq β] : DecidableEq (Std.HashMap Nat β)
  | ⟨⟨⟨n,bs⟩,wf⟩⟩,⟨⟨⟨m,cs⟩,wg⟩⟩ =>
    decidable_of_iff (n=m ∧ bs=cs) (by
      constructor
      · rintro ⟨rfl,rfl⟩; rfl
      · intro h; cases h; exact ⟨rfl,rfl⟩)

/-- Worker states often share a buffer initializer. For different
    functions, test equality at each index in a tail-recursive loop. -/
scoped instance {β : Type u} [DecidableEq β] : DecidableEq (Fin n → β) := fun f g =>
  withPtrEqDecEq f g fun _ =>
    decidable_of_iff (n.all fun i h => decide (f ⟨i,h⟩ = g ⟨i,h⟩)) (by
      rw [Nat.all_eq_finRange_all,List.all_eq_true]
      constructor
      · intro ok; funext i
        exact of_decide_eq_true (ok i (List.mem_ofFn.mpr ⟨i,rfl⟩))
      · rintro rfl; simp)

end Vive.C.Service.Body
