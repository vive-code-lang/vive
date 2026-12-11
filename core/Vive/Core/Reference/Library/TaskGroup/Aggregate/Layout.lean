-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Reader

/-! A loop boundary only retains its public inputs and
    the live storage, cursor and accumulator. All other
    slots are carried exactly through a saved frame. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Interleaving.CallTree (Boundary boundary)
open Adapter (Template)
structure Layout where
  size : Nat
  token : Nat
  jobs : Nat
  table : Nat
  flag : Nat

structure Head extends Layout where
  pc : Nat
  cursor : Nat
  bound : Nat

def Layout.model (l : Layout) (acc jobs rows : Cell) : Cells :=
  let a := (Template.privateSlots l.size : Cells).set! l.flag .vacant
  let b := ((a.set! 0 (w .workers)).set! 1 (w .reject)).set! 2 acc
  ((b.set! l.token (o .token)).set! l.jobs jobs).set! l.table rows

def Head.at (l : Head) (c : Config) (a : Cells) (i : Cell) : Point := ⟨l.pc,(a.set! l.cursor i).set! l.bound (num c.count)⟩
def Head.make (l : Head) (c : Config) (i jobs : Cell) := l.at c (l.toLayout.model .vacant jobs .vacant) i
def Head.build (l : Head) (c : Config) := l.make c (w .index) (o .jobs)
def Head.items (l : Head) (c : Config) (i acc rows : Cell) := l.at c (l.toLayout.model acc (o .rest) rows) i
def Head.read (l : Head) (c : Config) := l.items c (w .index) (w .acc) (o .rows)
def opening (prior : Bool) := if prior then w .kept else num 0

def first (q : CheckedProc) := Transfer.Point.first q request
def Layout.submit (l : Layout) (pc : Nat) : Point := ⟨pc,l.model (num 0) (o .jobs) .vacant⟩
def Layout.pick (l : Layout) (pc : Nat) (acc : Cell) : Point := ⟨pc,l.model acc (o .rest) .vacant⟩
def Layout.query (l : Layout) (pc : Nat) := l.pick pc (w .acc)
def Layout.remove (l : Layout) (pc : Nat) (acc jobs : Cell) : Point := ⟨pc,(l.model acc jobs .vacant).set! l.flag (w .flag)⟩
def Layout.drain (l : Layout) (pc : Nat) := l.remove pc (w .acc) (o .jobs)

variable {c : Config}
def State.save (s : State c) (saved : Slots) := {s with saved}
def building (x : Request c) (i := 0) : State c := {x,i}
def collecting (x : Request c) (kept : Nat) (flag : Bool) (i : Nat) (acc : UInt64) : State c := {x,kept,flag,i,acc}
def after (x : Request c) (kept : Nat) (flag : Bool) := collecting x kept flag c.size 0

abbrev Path (c : Config) (p : Checked) (q : CheckedProc) (phase : Phase) (source target : Point) (mem := 0) :=
  Transfer.Landing (env c phase) (boundary p) q source target mem

def path? (c : Config) (view : Boundary p) (q : CheckedProc) (phase : Phase) (source target : Point) (mem := 0)
    (again := false) : Option (PLift (Path c p q phase source target mem)) :=
  view.read fun graph => Transfer.land? (reader graph c phase) q source target mem again

abbrev runs (p : Checked) (q : CheckedProc) (oracle : Provider.Oracle σ) (pt : Point) (s : State c) :=
  Provider.Execution (boundary p) s.x.policy oracle (pt.at q s.view) [] s.x.mem

def Active (p : Checked) (q : CheckedProc) (oracle : Provider.Oracle σ) (pt : Point) (s : State c) (h : σ)
    (stop : Machine.Stop) (mem : Memory) (k : σ) := ∃ saved, runs p q oracle pt (s.save saved) h stop mem k

def Represents (src : Point) (x : State c) (dst : Point) (y : State c) :=
  ∀ old saved, src.pc = dst.pc ∧ ((x.save old).view.withSaved saved).slots src.slots = (y.save saved).view.slots dst.slots

theorem State.saved_ok {saved : Slots} (s : State c) (h : s.valid phase) : (s.save saved).valid phase := by cases phase <;> exact h

theorem Path.go {x y : State c} {oracle : Provider.Oracle σ}
    (path : Path c p q phase src dst n) (repr_ : Represents dst x tail y)
    (ok : x.valid phase) (pol : x.x.policy = y.x.policy) (used : x.memory n = y.x.mem)
    (exec : Active p q oracle src x h stop mem k) : Active p q oracle tail y h stop mem k := by
  obtain ⟨old,at_⟩ := exec
  obtain ⟨saved,path⟩ := path.reaches ⟨x.save old,x.saved_ok ok⟩
  have done_ := path.mp at_
  have m : (x.save old).memory n = x.memory n := by cases n <;> rfl
  obtain ⟨pc,slots⟩ := repr_ old saved
  change Provider.Execution _ x.x.policy oracle _ [] ((x.save old).memory n) h stop mem k at done_
  simp only [Transfer.Point.at,env,pc,slots,pol,m,used] at done_
  exact ⟨saved,done_⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
