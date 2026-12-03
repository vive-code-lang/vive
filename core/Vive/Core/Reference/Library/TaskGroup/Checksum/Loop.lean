-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Reader

/-! Use the same induction for construction and collection.
    At each head the carried slots name the exact buffer
    or indexed table and the accumulated checksum. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Transfer (Landing)
open Adapter (Template)
open Provider (Execution Oracle)

structure Layout where
  size : Nat
  token : Nat
  jobs : Nat
  table : Nat

structure Head extends Layout where
  pc : Nat
  index : Nat
  acc : Option Nat

inductive Position where | first | here | next

def Position.index : Position → Cell | .first => .word (.lit 0) | .here => w .index | .next => w .next
def Position.jobs : Position → Cell | .first => o .empty | .here => o .jobs | .next => o .inserted
def Position.table : Position → Cell | .first => o .full | .here => o .results | .next => o .taken
def Position.acc : Position → Cell | .first => .word (.lit 0) | .here => w .acc | .next => w .plus

def Head.fields (l : Head) : Cells :=
  let a := Template.privateSlots l.size
  ((((a.set! 0 (w .count)).set! 1 (w .workers)).set! 2 (w .rounds)).set! 3 .vacant).set! l.token (o .token)

def Head.vars (l : Head) (p : Position) : Cells :=
  let a := l.fields.set! l.index p.index
  match l.acc with
  | none => (a.set! l.jobs p.jobs).set! l.table .vacant
  | some k => ((a.set! l.jobs (o .empty)).set! l.table p.table).set! k p.acc

def Head.point (l : Head) (p : Position) : Point := ⟨l.pc,l.vars p⟩
def Head.frame (l : Head) (q : CheckedProc) (x : Request) (i : Nat) (saved : Slots) :=
  (l.point .here).at q (inst x i saved).structured

private theorem normalized (l : Head) (x : Request) (i : Nat) (m : Memory) (old saved : Slots) :
    (l.point .first).at q ((inst x i old).structured.withSaved saved) = l.frame q {x with mem := m} 0 saved := by
  simp only [Head.frame,Head.point,Transfer.Point.at,Head.vars,Head.fields]
  cases l.acc <;> simp only [Adapter.Env.put,Adapter.Env.privateSlots] <;> rfl

private theorem successor (l : Head) (x : Request) (i : Nat) (old saved : Slots) :
    (l.point .next).at q ((inst x i old).structured.withSaved saved) = l.frame q x (i+1) saved := by
  simp only [Head.frame,Head.point,Transfer.Point.at,Head.vars,Head.fields]
  cases l.acc <;> simp only [Adapter.Env.put,Adapter.Env.privateSlots] <;> rfl

abbrev Runs (p : Checked) (q : CheckedProc) (pt : Point) (oracle : Oracle σ) (s : Sample b) :=
  Execution p s.x.policy oracle (pt.at q (env s)) [] s.x.mem

abbrev ready (x : Request) (saved : Slots) : Sample .done := ⟨x,x.size,rfl,saved⟩

structure Loop (phase : Phase) (p : Checked) (q : CheckedProc) (start : Point) (after : Nat) where
  head : Head
  enter : Landing (env (b := phase)) p q start (head.point .first) after
  advance : Landing (env (b := .more)) p q (head.point .here) (head.point .next) 0

def loop? (phase : Phase) (p : Checked) (q : CheckedProc) (start : Point) (after : Nat) (l : Head) :
    Option (Loop phase p q start after) := do
  let pre ← Transfer.land? (reader p phase) q start (l.point .first) after
  let step ← Transfer.land? (reader p .more) q (l.point .here) (l.point .next) (again := true)
  return ⟨l,pre.down,step.down⟩

def Loop.exit (l : Loop b p q first a) := l.head.point .here
variable (loop : Loop phase p q first after) {oracle : Oracle σ} {x : Request}

theorem Loop.walk (xs : i+n = x.size)
    (at_ : Execution p x.policy oracle (loop.head.frame q x i saved) [] x.mem h stop mem k) :
    ∃ saved, Runs p q loop.exit oracle (ready x saved) h stop mem k := by
  induction n generalizing i saved with
  | zero => rw [Nat.add_zero] at xs; subst i; exact ⟨saved,at_⟩
  | succ n ih =>
    let s : Sample .more := ⟨x,i,show i < x.size by omega,saved⟩
    obtain ⟨stash,step⟩ := loop.advance.reaches s
    have done_ := step.mp at_
    change Execution p x.policy oracle ((loop.head.point .next).at q ((inst x i saved).structured.withSaved stash)) [] x.mem h stop mem k at done_
    rw [successor] at done_
    exact ih (by omega) done_

theorem Loop.runs (s : Sample phase) (at_ : Runs p q first oracle s h stop mem k) :
    ∃ stash, Runs p q loop.exit oracle (ready {s.x with mem := memory s.x after} stash) h stop mem k := by
  obtain ⟨saved,path⟩ := loop.enter.reaches s
  have done_ := path.mp at_
  change Execution p s.x.policy oracle ((loop.head.point .first).at q ((inst s.x s.i s.saved).structured.withSaved saved))
    [] (memory s.x after) h stop mem k at done_
  rw [normalized loop.head s.x s.i (memory s.x after)] at done_
  exact loop.walk (Nat.zero_add _) done_

end Vive.Core.Reference.Library.TaskGroup.Checksum
