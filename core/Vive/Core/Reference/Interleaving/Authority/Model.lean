-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution
import Vive.Core.Typing.Grants
import Vive.Model.Scheduler.Grants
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

abbrev Cursor := Interface.Settlement.Cursor

abbrev Request := Interface.Settlement.Request

/-- Interference preserves the cursor of the frame that owns the transaction. -/
def Tolerates (id : Nat) (d : Territory) (g h : Store) (c f : Cursor) :=
  (model id).tolerates d g h ∧ Interface.Settlement.Allows d.2.2 c f

def Agrees (id : Nat) (c : Cursor) (g : Store) := ∀ s ∈ c, g.2.2 = s.store id

/-- The physical effect and the corresponding settlement request. -/
structure Acts (id : Nat) (d : Territory) (g h : Store) (c : Cursor) (e : Option Request) : Prop where
  physical : (model id).acts d g h
  permits : Interface.Settlement.Permits d.2.2 c e
  agree : Agrees id c g → Agrees id (c.advance e) h

structure Held (id : Nat) (d : Territory) (t : Ctx) (x : Local) (g : Store) (cursor : Cursor := none) : Prop where
  empty : d.1.1 = []
  fit : (model id).rep d t x g
  records : Interface.Settlement.Records id cursor d.2.2 t.2.2 g.2.2

variable {id : Nat}

theorem Acts.silent : Acts id d g g cursor none := ⟨(laws id).refl _ _,.silent,by simp⟩

theorem Held.acts (held : Held id d t x h (Interface.Settlement.Cursor.advance c e))
    (change : (model id).acts d g h) (ok : Interface.Settlement.Permits d.2.2 c e) : Acts id d g h c e := by
  refine ⟨change,ok,fun synced s seen => ?_⟩
  by_cases owner : d.2.2 = some true
  · exact (held.records s seen owner).2
  rw [ok.stationary owner] at seen
  rw [← synced s seen]
  have same := change.2.2
  cases tag : d.2.2 with
  | none => rw [tag] at same; exact same.symm
  | some b =>
    cases b
    · rw [tag] at same; exact (same rfl).symm
    · contradiction

theorem Acts.left (step : Acts id l g h c e) (family : (model id).family k d l r) :
    Acts id d g h c e ∧ Tolerates id r g h c (c.advance e) := by
  obtain ⟨act,tol⟩ := (laws id).left family step.physical
  obtain ⟨ok,allow⟩ := step.permits.left family.2.2
  exact ⟨⟨act,ok,step.agree⟩,tol,allow⟩

theorem Acts.right (step : Acts id r g h c e) (family : (model id).family k d l r) :
    Acts id d g h c e ∧ Tolerates id l g h c (c.advance e) := by
  obtain ⟨act,tol⟩ := (laws id).right family step.physical
  obtain ⟨ok,allow⟩ := step.permits.right family.2.2
  exact ⟨⟨act,ok,step.agree⟩,tol,allow⟩

theorem Tolerates.descend (ok : Tolerates id d g h c f) (family : (model id).family k d l r) :
    Tolerates id l g h c f ∧ Tolerates id r g h c f := by
  obtain ⟨lt,rt⟩ := (laws id).descend family ok.1
  obtain ⟨lc,rc⟩ := ok.2.split family.2.2
  exact ⟨⟨lt,lc⟩,rt,rc⟩

theorem Held.rows (h : Held id d t x g cursor) : x.1.1 = [] := by
  have eq := h.fit.1.1.bankPerm.length_eq
  simpa [System.banks, h.empty] using eq

theorem Held.widen (h : Held id d t x g cursor) (fits : Standard.rules.fits t u) : Held id d u x g cursor :=
  ⟨h.empty, (laws id).widen fits h.fit,
   h.records.widen (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).2).2⟩

theorem Held.stable (h : Held id d t x g cursor) (ok : Tolerates id d g v cursor f) : Held id d t x v f :=
  ⟨h.empty,(laws id).stable ok.1 h.fit,h.records.stable ok.2 ok.1.2.2⟩

theorem Held.partition (h : Held id d t x g cursor) (valid : (model id).world g)
    (cut : Standard.rules.split k t = some (s,u)) :
    ∃ y z l r, Scheduler.partition k x = .ok (y,z) ∧ (model id).family k d l r ∧
      Held id l s y g cursor ∧ Held id r u z g cursor := by
  obtain ⟨y,z,l,r,ran,family,left,right⟩ := (laws id).partition cut h.fit valid
  have nils := family.1.1.1
  rw [h.empty, List.nil_perm] at nils
  obtain ⟨ls,rs⟩ := List.append_eq_nil_iff.mp nils
  obtain ⟨ll,rr⟩ := h.records.split (Link.split_right (Link.split_right cut)) family.2.2
  refine ⟨y,z,l,r,?_,family,⟨ls,left,ll⟩,⟨rs,right,rr⟩⟩
  unfold Scheduler.partition
  rw [ran]
  rfl

theorem Held.rejoin (left : Held id l s y g cursor) (right : Held id r u z g cursor)
    (family : (model id).family k d l r) (valid : (model id).world g)
    (join : Standard.rules.join k s u = some t) :
    ∃ x, Scheduler.rejoin k y z = .ok x ∧ Held id d t x g cursor := by
  obtain ⟨x,run,h⟩ := (laws id).recombine join family left.fit right.fit valid
  have nils := family.1.1.1
  simp only [left.empty,right.empty,List.nil_append,List.perm_nil] at nils
  have phase := left.records.join right.records (Link.join_right (Link.join_right join)) family.2.2
  refine ⟨x,?_,⟨nils,h,phase⟩⟩
  unfold Scheduler.rejoin
  rw [run]
  rfl

/-- A tail return keeps the callee's last received value and status,
    alongside the rejoined rights. -/
def tailLocal (tail : Bool) (child joined : Local) : Local :=
  if tail then ((joined.1.1,{child.1.2 with owned := joined.1.2.owned}),joined.2) else joined

theorem Held.tailLocal (child : Held id l s y g cursor) (joined : Held id d t x g cursor) :
    Held id d t (tailLocal tail y x) g cursor := by
  cases tail
  · exact joined
  have ch := joined.fit.1.2
  exact ⟨joined.empty,⟨⟨joined.fit.1.1, ⟨ch.shape,ch.subset,ch.link,child.fit.1.2.payload⟩⟩,joined.fit.2⟩,joined.records⟩

end Vive.Core.Reference.Interleaving.Authority
