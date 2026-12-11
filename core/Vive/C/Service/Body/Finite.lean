-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
/-! Executable equality for finite inputs and for the concrete sparse
maps representing storage. Equal maps here have identical buckets,
which suffices when collapsing repeated states in a schedule search. -/
namespace Vive.C.Service.Body
open Std.DHashMap.Internal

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

scoped instance [DecidableEq β] : DecidableEq (Fin n → β) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) ⟨funext,fun h i => congrFun h i⟩

end Vive.C.Service.Body
