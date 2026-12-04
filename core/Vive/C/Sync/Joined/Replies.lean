-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Call

/-! The four public response shapes used by the joined protocol. Creation can refuse. Only checking a token turns a nonzero raw word into a refused public exit. Reads and updates expose their observed word, and the remaining operations acknowledge completion. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Scheduled (Note Initialized)
open Runtime (Installed driver Profiles)
open Atomic (Reply)
variable {p : Core.Checked} {q : Core.CheckedProc} {lib : Installed text}
variable {c : Command} {pt : Point} {s : State}

def ack : Reply := ⟨true,none⟩
def val (w : UInt64) : Reply := ⟨true,some w⟩
def init (k : Option UInt64) : Reply := ⟨k.isSome,k⟩

inductive Kind where | create | ack | read | test deriving DecidableEq

def kind : Command → Kind
  | .newToken | .newCounter _ => .create
  | .compare .. | .increase _ | .load => .read
  | .check => .test
  | _ => .ack

private theorem ack_eq {r : Reply} (op : kind c = .ack) (ok : Initialized c.role r) :
    r = ack ∧ c.tag r = true ∧ s.after c r = s := by
  obtain ⟨shape,yes⟩ := ok
  rcases r with ⟨b,n⟩
  cases c <;> try contradiction
  all_goals cases b <;> cases n <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩

private theorem val_eq {r : Reply} (op : kind c = .read) (ok : Initialized c.role r) :
    ∃ n, r = val n ∧ c.tag r = true ∧ s.after c r = {s with old := n} := by
  obtain ⟨shape,yes⟩ := ok
  rcases r with ⟨b,n⟩
  cases c <;> try contradiction
  all_goals cases b <;> cases n <;> first | contradiction | exact ⟨_,rfl,rfl,rfl⟩

private theorem creation {r : Reply} (op : kind c = .create) (ok : Initialized c.role r) :
    ∃ key, r = init key ∧ c.tag r = key.isSome := by
  refine ⟨r.output,?_⟩
  obtain ⟨shape,yes⟩ := ok
  rcases r with ⟨b,n⟩
  cases c <;> try contradiction
  all_goals cases b <;> cases n <;> first | contradiction | exact ⟨rfl,rfl⟩

def added (id n w : UInt64) : Note := ⟨.modify id .add n,val w⟩
def compared (id x y w : UInt64) : Note := ⟨.compare id x y,val w⟩
def sent (id : UInt64) : Note := ⟨.store id 1,ack⟩
def loaded (id w : UInt64) : Note := ⟨.load id,val w⟩
def cloned (id : UInt64) : Note := ⟨.clone id,ack⟩
def dropped (id : UInt64) : Note := ⟨.release id,ack⟩
def created (a : UInt64) (k : Option UInt64) : Note := ⟨.create a k,init k⟩

variable (v : Visit p q pt c) (pr : Profiles p) (ran : run (driver lib e) p q pt s log tag slots)
include pr ran

theorem Visit.sent (op : kind c = .ack) : ∃ xs, log = c.note s ack :: xs ∧ run (driver lib e) p q (v.next true) s xs tag slots := by
  obtain ⟨r,xs,valid,eq,tail⟩ := v.replies pr ran
  obtain ⟨rfl,yes,same⟩ := ack_eq (s := s) op valid
  rw [yes,same] at tail
  exact ⟨xs,eq,tail⟩

theorem Visit.observed (op : kind c = .read) : ∃ w xs, log = c.note s (val w) :: xs ∧
    run (driver lib e) p q (v.next true) {s with old := w} xs tag slots := by
  obtain ⟨r,xs,valid,eq,tail⟩ := v.replies pr ran
  obtain ⟨w,rfl,yes,same⟩ := val_eq (s := s) op valid
  rw [yes,same] at tail
  exact ⟨w,xs,eq,tail⟩

theorem Visit.created (op : kind c = .create) : ∃ k xs, log = c.note s (init k) :: xs ∧
    run (driver lib e) p q (v.next k.isSome) (s.after c (init k)) xs tag slots := by
  obtain ⟨r,xs,valid,eq,tail⟩ := v.replies pr ran
  obtain ⟨w,rfl,yes⟩ := creation op valid
  rw [yes] at tail
  exact ⟨w,xs,eq,tail⟩

theorem Visit.checked (v : Visit p q pt .check) :
    ∃ w xs, log = loaded s.token w :: xs ∧ run (driver lib e) p q (v.next (w == 0)) s xs tag slots := by
  obtain ⟨⟨b,n⟩,xs,⟨writes,yes⟩,eq,tail⟩ := v.replies pr ran
  cases b <;> cases n <;> try contradiction
  exact ⟨_,xs,eq,tail⟩

end Vive.C.Sync.Joined
