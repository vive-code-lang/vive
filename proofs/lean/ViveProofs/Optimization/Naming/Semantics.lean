-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Meaning

/-! Characterize all original definitions represented by a single SSA name, including cyclic joins. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
theorem described {path : Routes cfg} (valid : Indexed cfg) (n : Nat) : Described path n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pc i v key base arrived name
    have got : At path pc i v := ⟨_,arrived⟩
    cases name with
    | fixed hold => exact .same base got (arrived.fixed valid hold).symm
    | parameter => exact ⟨.inr ⟨n,by omega,_,_,rfl,arrived⟩,.refl⟩
    | orphan none_ =>
      obtain ⟨e,mem,_⟩ := arrived.before
      rw [none_] at mem
      contradiction
    | write hit =>
      have located := valid.origin arrived hit
      obtain ⟨_,_,d,_⟩ := located.sent arrived
      exact .same base got (d.output located.1)
    | copied hit earlier =>
      have located := valid.origin arrived hit
      obtain ⟨m,lt,d,forward⟩ := located.sent arrived
      obtain ⟨src,back⟩ := d.source located.1
      exact (ih m lt base src earlier).next (by omega) (back.trans forward)
    | rewind distinct none_ earlier =>
      have located := valid.previous pc arrived.bound i arrived.width
      rw [none_] at located
      obtain ⟨m,le,prev,lt,relay⟩ := Passage.rewind located arrived
      exact (ih m (lt distinct) base prev earlier).next le relay
    | sole one src =>
      obtain ⟨m,lt,d,relay⟩ := arrived.sole one
      exact (Described.incoming (ih m lt) base d src).next (by omega) relay
    | earlier one src =>
      obtain ⟨m,lt,d,relay⟩ := (valid.shortcut pc arrived.bound _ one).rewind arrived
      exact (Described.incoming (ih m lt) base d src).next (by omega) relay
    | common rows order read merge =>
      obtain ⟨e,mem,possible,m,lt,sent⟩ := arrived.before
      obtain ⟨incoming,row⟩ := row_for order mem
      have seen := Described.incoming (ih m lt) base sent (read _ _ row)
      rcases common merge (List.mem_map_of_mem (f:=Prod.snd) row) with self | other
      · change incoming = .param pc i at self
        rw [self] at seen
        obtain ⟨l,le,prior⟩ := seen.reached.parameter base
        exact (ih l (by omega) base prior (.common rows order read merge)).next (by omega) .refl
      change incoming = key at other
      rw [other] at seen
      exact seen.next (by omega) (.via arrived.width possible)

theorem delivered {path : Routes cfg} (valid : Indexed cfg) (base : Ground v)
    (sent : Delivered path v n e i) (src : Incoming cfg e i key) :
    Matches path v n key (On path e i) := Described.incoming (described valid n) base sent src

def Inhabits (at_ : Value → Prop) := ∃ v, Ground v ∧ at_ v

/-- At a slot with a reaching ground definition, the raw SSA name
    describes exactly the set of definitions that can reach that slot. -/
theorem name_iff {path : Routes cfg} (valid : Indexed cfg) (active : Inhabits (At path pc i))
    (read : Named cfg pc i key) (base : Ground v) : At path pc i v ↔ Meaning path key v := by
  constructor
  · intro ⟨n,h⟩
    exact (described valid n base h read).reached.meaning base
  obtain ⟨w,ground,n,h⟩ := active
  exact (described valid n ground h read).reflects _

theorem incoming_iff {path : Routes cfg} (valid : Indexed cfg) (active : Inhabits (On path e i))
    (read : Incoming cfg e i key) (base : Ground v) : On path e i v ↔ Meaning path key v := by
  constructor
  · intro ⟨n,h⟩
    exact (delivered valid base h read).reached.meaning base
  obtain ⟨w,ground,n,h⟩ := active
  exact (delivered valid ground h read).reflects _

theorem same_raw {path : Routes cfg} (valid : Indexed cfg)
    (from_ : Inhabits (At path pc i)) (to_ : Inhabits (At path pc j))
    (old : Named cfg pc i key) (new_ : Named cfg pc j key) (base : Ground v) :
    At path pc i v ↔ At path pc j v :=
  (name_iff valid from_ old base).trans (name_iff valid to_ new_ base).symm

end ViveProofs.Optimization.Naming
