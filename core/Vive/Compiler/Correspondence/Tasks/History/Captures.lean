-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Gate
import Vive.Compiler.Correspondence.Tasks.Prefix.Transfer

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Activation)
open Prefix (Demand Values targets finalJob)
open Partition (Tree Gate supplied)
open Library (word)

/-- Scalar values required by one lexical call in its entry frame. -/
def Scalars (v : Values) (worker : Demand) (a : Activation) :=
  ∀ (slot : Nat) value, worker.captures[slot]? = some (some value) → a.frame.slots[slot]? = some (word (value.get v))

/-- Retain the slot in the current helper that gives each later
    worker its lexical scalar capture. -/
def Sent (v : Values) (workers : List Demand) (tree : Tree p dir jobs fore q n) (args : Slots) :=
  ∀ (i : Nat) w (j : Nat) x, workers[i]? = some w → w.captures[j]? = some (some x) →
    ∃ k, tree.origin i j = some k ∧ args[k]? = some (word (x.get v))

theorem sent (c : Prefix.Setup s p q) (args : c.path.exit.retains v slots) :
    Sent v s.workers c.tree slots := by
  intro i w j x wi wj
  obtain ⟨idx,rfl⟩ := List.getElem?_eq_some_iff.mp wi
  obtain ⟨jdx,val⟩ := List.getElem?_eq_some_iff.mp wj
  have eq := c.records ⟨i,idx⟩ ⟨j,jdx⟩
  change (c.tree.origin i j).bind c.path.exit.sends = s.workers[i].captures[j].map Prefix.Cell.value at eq
  rw [val] at eq
  cases where_ : c.tree.origin i j <;> simp [where_] at eq
  exact ⟨_,rfl,args _ _ eq⟩

theorem Sent.front {target : Partition.Names job q}
    (h : Sent v [worker] (Tree.front (p := p) (dir := dir) (argc := n) target) args) :
    Scalars v worker (Partition.original q args stack banks saved) := by
  intro j x hit
  obtain ⟨k,origin,val⟩ := h 0 _ j x rfl hit
  cases origin
  exact Partition.entered val

variable {rest : Slots} {g : Gate p q dir rest.size} {tree : Tree p dir jobs fore g.next.proc g.site.left.slots.length}
variable {name : Partition.Names job g.child.proc} {receives : g.site.right.slots[job.slot]? = some 1}
variable {moves : Partition.Sends g.site.left.slots (Partition.rootSlot jobs fore)}
variable {cuts : Partition.Passes g.site.left.slots jobs.length}

theorem Sent.first (h : Sent v (w :: ws) (Tree.more g name receives moves cuts tree) (supplied base pivot.toUInt64 rest)) :
    Scalars v w (childWorker g base pivot bank) := by
  intro j x hit
  obtain ⟨_,from_,value⟩ := h 0 _ j x rfl hit
  exact Partition.entered (g.forward from_ value)

theorem Sent.next (h : Sent v (w :: ws) (Tree.more g name receives moves cuts tree) (supplied base pivot.toUInt64 rest)) :
    Sent v ws tree (g.nextArgs base pivot rest) := by
  intro i other j x idx hit
  obtain ⟨k,from_,value⟩ := h (i+1) _ j x idx hit
  change (tree.origin i j).bind (Partition.forward g.site.left) = some k at from_
  cases where_ : tree.origin i j <;> simp [where_] at from_
  exact ⟨_,rfl,g.forward from_ value⟩

end Vive.Compiler.Correspondence.Tasks.History
