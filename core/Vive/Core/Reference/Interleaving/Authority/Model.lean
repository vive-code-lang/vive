-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler
import Vive.Core.Typing.Grants
import Vive.Model.Scheduler
import Vive.Protocol.Linked

/-! The data interpreter keeps physical slots in its frame. Only the
    channel endpoints, publication and transaction live in `Activation.held`.
    Apply the common library laws with an empty system territory. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

abbrev Store := Standard.Shared 3
abbrev model (id : Nat) := Standard.model 1 Standard.ticket id
abbrev laws (id : Nat) := Standard.laws 1 Standard.ticket id
abbrev runtime := Standard.runtime 1 Standard.ticket

structure Held (id : Nat) (d : Territory) (t : Ctx) (x : Local) (g : Store) : Prop where
  empty : d.1.1 = []
  fit : (model id).rep d t x g

variable {id : Nat}

theorem Held.rows (h : Held id d t x g) : x.1.1 = [] := by
  have eq := h.fit.1.1.bankPerm.length_eq
  simpa [System.banks, h.empty] using eq

theorem Held.widen (h : Held id d t x g) (fits : Standard.rules.fits t u) : Held id d u x g :=
  ⟨h.empty, (laws id).widen fits h.fit⟩

theorem Held.stable (h : Held id d t x g) (ok : (model id).tolerates d g v) : Held id d t x v :=
  ⟨h.empty, (laws id).stable ok h.fit⟩

theorem Held.partition (h : Held id d t x g) (valid : (model id).world g)
    (cut : Standard.rules.split k t = some (s,u)) :
    ∃ y z l r, Scheduler.partition k x = .ok (y,z) ∧ (model id).family k d l r ∧
      Held id l s y g ∧ Held id r u z g := by
  obtain ⟨y,z,l,r,ran,family,left,right⟩ := (laws id).partition cut h.fit valid
  have nils := family.1.1.1
  rw [h.empty, List.nil_perm] at nils
  obtain ⟨ls,rs⟩ := List.append_eq_nil_iff.mp nils
  refine ⟨y,z,l,r,?_,family,⟨ls,left⟩,⟨rs,right⟩⟩
  unfold Scheduler.partition
  rw [ran]
  rfl

theorem Held.rejoin (left : Held id l s y g) (right : Held id r u z g)
    (family : (model id).family k d l r) (valid : (model id).world g)
    (join : Standard.rules.join k s u = some t) :
    ∃ x, Scheduler.rejoin k y z = .ok x ∧ Held id d t x g := by
  obtain ⟨x,run,h⟩ := (laws id).recombine join family left.fit right.fit valid
  have nils := family.1.1.1
  simp only [left.empty,right.empty,List.nil_append,List.perm_nil] at nils
  refine ⟨x,?_,⟨nils,h⟩⟩
  unfold Scheduler.rejoin
  rw [run]
  rfl

/-- A tail return keeps the callee's last received value and status,
    alongside the rejoined rights. -/
def tailLocal (tail : Bool) (child joined : Local) : Local :=
  if tail then ((joined.1.1,{child.1.2 with owned := joined.1.2.owned}),joined.2) else joined

theorem Held.tailLocal (child : Held id l s y g) (joined : Held id d t x g) :
    Held id d t (tailLocal tail y x) g := by
  cases tail
  · exact joined
  have ch := joined.fit.1.2
  exact ⟨joined.empty, ⟨joined.fit.1.1, ⟨ch.shape,ch.subset,ch.link,child.fit.1.2.payload⟩⟩, joined.fit.2⟩

end Vive.Core.Reference.Interleaving.Authority
