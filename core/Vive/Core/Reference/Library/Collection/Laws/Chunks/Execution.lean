-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Chunks.Walk

/-! Replay a sequence of actual selected calls. Each successful
    returned owner token is the next argument token. The regions
    account for every element of the original interval exactly once
    when the schedule exhausts the iterator. -/
namespace Vive.Core.Reference.Library.Collection

namespace Chunks
open Sequence (view)
open Geometry (Bounds Interval)
variable {r : Input} {back e : Bool}

private def assign (r : Input) (t : Token Scalar) : Input :=
  { r with scalar :=
    fun n => evaluate r (match n with
      | "first" => t.first | "stop" => t.stop | "width" => t.size
      | "short" => t.short | "count" => t.count | "reverse" => t.reverse | _ => arg n) }
private theorem rebuilt (r : Input) (t : Token Scalar) : bounds (assign r t)=decode r t := rfl
private def resume (r : Input) (back e : Bool) :=
  assign r (after (forward r back) back e (decide ((bounds r).count=1)) (chosen r back e))
private theorem advanced (h : valid r e) (nz : live r) : bounds (resume r back e)=post r back e :=
  (rebuilt ..).trans (update_eq h nz _ (pick_eq h nz))

structure Workers (e : Bool) where
  graph : Bool → Checked
  proc : Bool → CheckedProc
  checked : ∀ back, Adapter.Implementation (next back e).spec (graph back) (proc back)

def range_ (data : Subarray Value) (w : Interval) := Value.slice data.array (data.start+w.first) (data.start+w.stop)
def publicSlots (data : Subarray Value) (cursor : Bounds) (out : Option Interval) :=
  #[some (Store.slice data),some (encode cursor),out.map (range_ data)]
def Workers.call (s : Workers e) (policy : RunPolicy) (m : Memory) (data : Subarray Value)
    (back : Bool) (before after : Bounds) (out : Option Interval) :=
  let f := Machine.frame (s.proc back) (publicSlots data before none)
  Returns (s.graph back) policy (s.checked back).cost.fixed f m out.isSome (publicSlots data after out) m

inductive Replay (s : Workers e) (policy : RunPolicy) (m : Memory) (data : Subarray Value) :
    Bounds → List Bool → Bounds → List Interval → Prop
  | stop : Replay s policy m data cursor [] cursor []
  | got : s.call policy m data dir cursor nxt (some interval) →
      Replay s policy m data nxt calls last intervals → Replay s policy m data cursor (dir::calls) last (interval::intervals)
  | empty : s.call policy m data dir cursor cursor none →
      Replay s policy m data cursor calls last intervals → Replay s policy m data cursor (dir::calls) last intervals

private theorem hit (s : Workers e) (h : valid r e) (nz : live r) :
    s.call r.policy r.mem (view.view r) back (bounds r) (post r back e) (Geometry.emit (bounds r) back e) := by
  have exec := executes (s.checked back) h
  simp only [result,nz,decide_true,↓reduceIte,Adapter.Call.runs] at exec
  exact exec
private theorem miss (s : Workers e) (h : valid r e) (no : ¬live r) :
    s.call r.policy r.mem (view.view r) back (bounds r) (bounds r) none := by
  have exec := executes (s.checked back) h
  simp only [result,no,decide_false,Bool.false_eq_true,↓reduceIte,Adapter.Call.runs] at exec
  exact exec
private theorem walkEmpty (z : t.count=0) (bs : List Bool) : Geometry.walk t e bs=⟨t,[]⟩ := by
  cases bs <;> simp [Geometry.walk,z]

theorem Workers.replay (s : Workers e) (h : valid r e) (bs : List Bool) :
    let w := Geometry.walk (bounds r) e bs
    Replay s r.policy r.mem (view.view r) (bounds r) bs w.left w.items := by
  induction bs generalizing r with
  | nil => exact .stop
  | cons back bs ih =>
    by_cases z : (bounds r).count=0
    · rw [walkEmpty z]
      refine .empty (miss (back:=back) s h (by unfold live; omega)) ?_
      have tail := ih h
      rw [walkEmpty z] at tail
      exact tail
    · have nz := Nat.pos_of_ne_zero z
      have same := advanced (back:=back) h nz
      have next_ : valid (resume r back e) e := by unfold valid; rw [same]; exact h.advance nz
      have tail := ih next_
      rw [same] at tail
      simp only [Geometry.walk,z,↓reduceIte]
      exact .got (hit (back:=back) s h nz) tail

theorem Workers.exhausts (s : Workers e) (h : valid r e) (bs : List Bool) (enough : (bounds r).count≤bs.length) :
    ∃ out chunks, Replay s r.policy r.mem (view.view r) (bounds r) bs out chunks ∧
      out.count=0 ∧ ∀ i, Geometry.occurrences i chunks=Geometry.contains i (Geometry.remainingRange (bounds r)) :=
  ⟨_,_,s.replay h bs,(h.walk bs).2.1.trans (Nat.sub_eq_zero_of_le enough),h.complete bs enough⟩
theorem Workers.fromStart (s : Workers e) (fit : Laws.bounded view r) (w : positive r) (rev : Bool)
    (calls : List Bool) (enough : (initial r view rev e).count ≤ calls.length) :
    ∃ out chunks, Replay s r.policy r.mem (view.view r) (initial r view rev e) calls out chunks ∧ out.count=0 ∧
      ∀ i, Geometry.occurrences i chunks=Geometry.contains i (Geometry.remainingRange (initial r view rev e)) := by
  let t := eval r (start (length view) rev e)
  let x := assign r t
  have same : bounds x = initial r view rev e := (rebuilt r t).trans (start_eq view fit w rev e)
  have h : valid x e := by
    unfold valid; rw [same]
    exact Geometry.created (g:=Rows.grid r) w rev e
  have res := s.exhausts h calls (by rw [same]; exact enough)
  rw [same] at res; exact res
end Chunks

end Vive.Core.Reference.Library.Collection
