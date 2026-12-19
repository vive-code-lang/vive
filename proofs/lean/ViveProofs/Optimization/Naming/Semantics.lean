-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Meaning

/-! Characterize all original definitions represented by a single SSA name, including cyclic joins. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
theorem described {path : Routes cfg} (n : Nat) : Described path n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pc i v key base arrived name
    have got : At path pc i v := ⟨_,arrived⟩
    cases name with
    | fixed hold => exact .same base got (arrived.fixed hold).symm
    | parameter => exact ⟨.inr ⟨n,by omega,_,_,rfl,arrived⟩,.refl⟩
    | orphan none_ =>
      obtain ⟨e,mem,_⟩ := arrived.before
      rw [none_] at mem
      contradiction
    | sole one src =>
      obtain ⟨m,lt,d,relay⟩ := arrived.sole one
      exact (Described.incoming (ih m lt) base d src).next (by omega) relay
    | common rows order read merge =>
      obtain ⟨e,mem,possible,m,lt,sent⟩ := arrived.before
      obtain ⟨incoming,row⟩ := row_for order mem
      have seen := Described.incoming (ih m lt) base sent (read _ _ row)
      rcases common merge row with self | other
      · change incoming = .param pc i at self
        rw [self] at seen
        obtain ⟨l,le,prior⟩ := seen.reached.parameter base
        exact (ih l (by omega) base prior (.common rows order read merge)).next (by omega) .refl
      change incoming = key at other
      rw [other] at seen
      exact seen.next (by omega) (.via arrived.width possible)

theorem delivered {path : Routes cfg} (base : Ground v)
    (sent : Delivered path v n e i) (src : Incoming cfg e i key) :
    Matches path v n key (On path e i) := Described.incoming (described n) base sent src

def Inhabits (at_ : Value → Prop) := ∃ v, Ground v ∧ at_ v

/-- At a slot with a reaching ground definition, the raw SSA name
    describes exactly the set of definitions that can reach that slot. -/
theorem name_iff {path : Routes cfg} (active : Inhabits (At path pc i))
    (read : Named cfg pc i key) (base : Ground v) : At path pc i v ↔ Meaning path key v := by
  constructor
  · intro ⟨n,h⟩
    exact (described n base h read).reached.meaning base
  obtain ⟨w,ground,n,h⟩ := active
  exact (described n ground h read).reflects _

theorem incoming_iff {path : Routes cfg} (active : Inhabits (On path e i))
    (read : Incoming cfg e i key) (base : Ground v) : On path e i v ↔ Meaning path key v := by
  constructor
  · intro ⟨n,h⟩
    exact (delivered base h read).reached.meaning base
  obtain ⟨w,ground,n,h⟩ := active
  exact (delivered ground h read).reflects _

theorem same_raw {path : Routes cfg}
    (from_ : Inhabits (At path pc i)) (to_ : Inhabits (At path pc j))
    (old : Named cfg pc i key) (new_ : Named cfg pc j key) (base : Ground v) :
    At path pc i v ↔ At path pc j v :=
  (name_iff from_ old base).trans (name_iff to_ new_ base).symm

end ViveProofs.Optimization.Naming
