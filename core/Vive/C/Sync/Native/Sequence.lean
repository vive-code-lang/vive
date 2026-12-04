-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Delivery

/-! Consume a finite sequential segment of provider operations between the entry, fork and final return. The concrete service uses the successive allocation decisions supplied by its caller. The independent symbolic checker observes the compiled segment by executing the recipes through the parsed requests. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Program)
open Joined (Sends)
open Scheduled (Note)
open Atomic (Heap)
open Bind (head)
abbrev Choices := List (Option UInt64)
def choose (keys : Choices) := keys.head?.join

structure Run (α : Type) where
  state : α
  history : List Note
  heap : Heap

def Run.prepend (xs : List Note) (r : Run α) := {r with history := xs ++ r.history}
def Run.before (m : Note) (r : Run α) := {r with history := m :: r.history}

def posts (p : Program) (start : TestHead) : List Recipe → Option TestHead
  | [] => some start
  | r::rs => (post p start r).bind fun next_ => posts p next_ rs

def pending : Head W V → Bool | .pending _ => true | _ => false

def drain (p : Program) (n : Nat) (text : String) (keys : Choices) (at_ : LiveHead) (h : Heap) : Nat → Option (Run LiveHead)
  | 0 => if pending at_ then none else some ⟨at_,[],h⟩
  | m+1 => if pending at_ then do
      let step_ ← send p n text at_ (choose keys) h
      let result ← drain p n text keys.tail step_.next_ step_.heap m
      return result.before step_.note
    else some ⟨at_,[],h⟩

def notes (x : Keys) (rs : List Recipe) := rs.map (·.note x)

inductive Batch : Heap → Choices → List Note → Heap → Prop
  | done : Batch h keys [] h
  | next {m : Note} (allowed : m.call.allocation (choose keys)) (issued : Sends h m t)
      (more : Batch t keys.tail xs k) : Batch h keys (m::xs) k

theorem waiting {p : Program} {start : TestHead} (sent : post p start r = some v) : pending (head f start) := by
  cases start <;> first | rfl | contradiction

theorem drained {x : Keys} {start : TestHead} (ok : Holds p n) (lib : Atomic.Checked text)
    (reached : posts p start rs = some last) (closed : pending last = false)
    (batch : Batch h choices (notes x rs) k) (bound : rs.length ≤ fuel) :
    drain p n text choices (head x.env.map start) h fuel = some ⟨head x.env.map last,notes x rs,k⟩ := by
  induction rs generalizing start h choices fuel with
  | nil =>
    cases reached
    cases batch
    cases last <;> cases fuel <;> first | rfl | contradiction
  | cons r rs ih =>
    obtain ⟨b,sent_,rest⟩ := Option.bind_eq_some.mp reached
    cases fuel
    · cases bound
    cases batch with
    | next allow provided tail =>
      have send_ := sent ok sent_ lib allow provided
      have more := ih rest tail (Nat.le_of_succ_le_succ bound)
      rw [drain,if_pos (waiting sent_),send_]
      simp only [bind,Option.bind,more,pure]
      rfl

end Vive.C.Sync.Native
