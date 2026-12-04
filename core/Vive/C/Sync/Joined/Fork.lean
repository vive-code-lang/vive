-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Worker
import Vive.Core.Reference.Library.Dialogue.Scheduled.Writes

/-! The actual launch either follows the unstarted branch or returns from a successful signaller and a refusing worker. Each child sees the same two allocation identities in disjoint public slots. It restores those identities and contributes its own local history. Their invocations are interleaved in the chronological journal. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Runtime (Installed Profiles driver)
open Scheduled (Note)
open Interleaving.CallTree (merge save)
open Vive.Memory (Interleave)
variable {p : Core.Checked} {q : Core.CheckedProc} {lib : Installed text}
variable {pt : Point} {s : State}

structure Config where
  start : UInt64
  goal : UInt64
  before_ : UInt64
  cleanup : UInt64
  deriving Repr, DecidableEq

def Both (c : Config) (t k : UInt64) (xs : List Note) :=
  ∃ a b, Signals t k c.start c.goal a ∧ Work t k c.before_ c.cleanup b ∧ Interleave a b xs

structure Fork (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) where
  gate : Core.Parallel.Site
  loc : Core.Parallel.site q (walk p q pt).pc = .ok gate
  left : Core.CheckedProc
  right : Core.CheckedProc
  leftHas : Machine.findProc p gate.left.name = .ok left
  rightHas : Machine.findProc p gate.right.name = .ok right
  lp : left.decl.nativeLeaf = none
  rp : right.decl.nativeLeaf = none
  args₁ : (walk p q pt).slots.gather gate.left.slots = actor
  args₂ : (walk p q pt).slots.gather gate.right.slots = actor
  signal : Signaler p left
  worker : Worker p right

def fork? (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) : Option (Fork p q pt) :=
  let t := walk p q pt
  match loc : Core.Parallel.site q t.pc with
  | .error _ => none
  | .ok f =>
    match l : Machine.findProc p f.left.name, r : Machine.findProc p f.right.name with
    | .ok left, .ok right => do
      if h : left.decl.nativeLeaf.isNone ∧ right.decl.nativeLeaf.isNone ∧ t.slots.gather f.left.slots = actor ∧ t.slots.gather f.right.slots = actor then
        let sv ← signaler? p left
        let wk ← worker? p right
        return ⟨f,loc,left,right,l,r,Option.isNone_iff_eq_none.mp h.1,Option.isNone_iff_eq_none.mp h.2.1,h.2.2.1,h.2.2.2,sv,wk⟩
      none
    | _,_ => none

def Fork.config (v : Fork p q pt) := Config.mk v.signal.trigger v.signal.target v.worker.inc v.worker.add
def Fork.next (v : Fork p q pt) (started : Bool) :=
  {walk p q pt with pc := if started then v.gate.continuation true false else v.gate.unstarted}

private theorem merge_eq {f : Machine.Frame} {gate : Core.Parallel.Site}
    (l : Prefix (Interleaving.gather f.slots gate.left) xs) (r : Prefix (Interleaving.gather f.slots gate.right) ys) :
    merge (save f gate) gate a xs b ys = {f with pc := gate.continuation a b} := by
  simp only [merge,save,ParallelReturn.joined_slots,Dialogue.Scheduled.putBack l,Dialogue.Scheduled.putBack r]

theorem Fork.join (v : Fork p q pt) (profile : Profiles p) (ran : run (driver lib e) p q pt s log tag slots) :
    run (driver lib e) p q (v.next false) s log tag slots ∨
      ∃ xs ys, log = xs ++ ys ∧ Both v.config s.token s.count xs ∧ run (driver lib e) p q (v.next true) s ys tag slots := by
  have h := walked ran
  obtain no | ⟨xs,ys,a,b,l,r,out,more,rfl,first_,second_,mix,tail⟩ := h.dispatched v.loc v.leftHas v.rightHas v.lp v.rp (fun _ _ _ => rfl)
  · exact .inl no
  let frame := (walk p q pt).at q (env s)
  have args (arm : Core.Parallel.Arm) (eq : (walk p q pt).slots.gather arm.slots = actor) :
      Interleaving.gather frame.slots arm = (env s).slots actor := by rw [←eq,(env s).args]; rfl
  have x := args v.gate.left v.args₁
  have y := args v.gate.right v.args₂
  rw [x] at first_
  rw [y] at second_
  obtain ⟨aa,rfl,values⟩ := v.signal.called profile first_
  obtain ⟨bb,rfl,vals⟩ := v.worker.called profile second_
  rw [←x] at values
  rw [←y] at vals
  rw [merge_eq values vals] at tail
  exact .inr ⟨out,more,rfl,⟨xs,ys,aa,bb,mix⟩,tail⟩

end Vive.C.Sync.Joined
