-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Launch

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

/-- A source worker's selected symbol and the physical argument
    position of its editable byte view. -/
structure Job where
  name : String
  slot : Nat
  deriving DecidableEq

abbrev Names (worker : Job) (q : CheckedProc) :=
  q.decl.name = worker.name ∧ q.decl.args[worker.slot]?.any (·.ty == .mutbytes) = true

def rootSlot (jobs : List Job) (front : Option Job) :=
  if jobs.isEmpty then front.map Job.slot else some 0

abbrev Sends (slots : List Nat) (dst : Option Nat) : Prop := (dst.all (fun i => slots[i]? == some 0)) = true
abbrev Passes (slots : List Nat) (n : Nat) := ∀ i : Fin n, slots[1+i.val]? = some (2+i.val)

/-- Each generated gate sends the next child its window through the
    right arm. The left arm carries the remaining view and pivots to
    the next gate or the final foreground. -/
inductive Tree (p : Checked) (dir : Bool) : List Job → Option Job → CheckedProc → Nat → Type where
  | idle (at_ : q.code[0]? = some (.ret true)) : Tree p dir [] none q argc
  | front (target : Names worker q) : Tree p dir [] (some worker) q argc
  | more (g : Gate p q dir n) (child : Names worker g.child.proc)
      (received : g.site.right.slots[worker.slot]? = some 1)
      (root : Sends g.site.left.slots (rootSlot others front))
      (cuts : Passes g.site.left.slots others.length)
      (tail : Tree p dir others front g.next.proc g.site.left.slots.length) :
      Tree p dir (worker :: others) front q (n+2)

/-- Validate a complete helper chain against source job identities.
    The recursive argument is the remaining source launch list. -/
def tree [DecidableEq Instr] (p : Checked) (dir : Bool) (jobs : List Job) (front : Option Job)
    (q : CheckedProc) (argc : Nat) : Result (Tree p dir jobs front q argc) := do
  match jobs with
  | [] =>
    match front with
    | none =>
      if h : q.code[0]? = some (.ret true) then return .idle h
      throw "expected idle foreground"
    | some target =>
      if h : Names target q then return .front h
      throw s!"expected foreground '{target.name}' with its mutable argument"
  | worker :: rest =>
    match argc with
    | 0 | 1 => throw "missing root or pivot"
    | n+2 =>
      let g ← gate p q dir n
      if h : Names worker g.child.proc ∧ g.site.right.slots[worker.slot]? = some 1 ∧
          Sends g.site.left.slots (rootSlot rest front) ∧ Passes g.site.left.slots rest.length then
        let tail ← tree p dir rest front g.next.proc g.site.left.slots.length
        return .more g h.1 h.2.1 h.2.2.1 h.2.2.2 tail
      throw s!"expected launch '{worker.name}' to receive its window and forward the remaining cuts"

open Library (word)

/-- Inputs to a generated helper. Each remaining launch has its
    own pivot word. Additional arguments hold snapshots and results. -/
structure Inputs (jobs : List Job) (front : Option Job) (n : Nat) (base : ByteView)
    (args : Slots) (pivots : List Nat) : Prop where
  width : args.size = n
  count : pivots.length = jobs.length
  storage : ∀ i : Nat, rootSlot jobs front = some i → args[i]? = some (view base)
  points : ∀ (i pivot : Nat), pivots[i]? = some pivot → args[1+i]? = some (word pivot.toUInt64)

theorem Inputs.extract (h : Inputs (child :: jobs) front (n+2) base args (pivot :: pivots)) :
    ∃ rest, rest.size = n ∧ args = supplied base pivot.toUInt64 rest := by
  have size := h.width
  have root := h.storage 0 rfl
  have point := h.points 0 pivot rfl
  obtain ⟨_ | ⟨a,_ | ⟨b,xs⟩⟩⟩ := args
  · simp at root
  · simp at point
  simp at root point
  subst a
  subst b
  exact ⟨xs.toArray,by simpa using size,by simp [supplied]⟩

theorem entered {i : Nat} (h : args[i]? = some v) : (entrySlots q args)[i]? = some v := by
  rw [entrySlots,Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp h).1,h]

private theorem shifts {i : Nat} : (#[a,b] ++ rest)[2+i]? = rest[i]? := by
  rw [Array.getElem?_append_right (by simp)]
  simp [Nat.add_sub_cancel_left]

private theorem Sends.get (one : Sends slots where_) (pick : where_ = some i) : slots[i]? = some 0 := by
  simpa [Sends,pick] using one

theorem Inputs.next (g : Gate p q dir rest.size) (moves : Sends g.site.left.slots (rootSlot jobs front))
    (cuts : Passes g.site.left.slots jobs.length)
    (h : Inputs (child :: jobs) front (rest.size+2) base (supplied base pivot.toUInt64 rest) (pivot :: pivots)) :
    Inputs jobs front g.site.left.slots.length (left dir base pivot) (g.nextArgs base pivot rest) pivots := by
  have count : pivots.length = jobs.length := by simpa using h.count
  refine ⟨by simp [Gate.nextArgs,Gate.inputs,Interleaving.gather],count,
    fun i eq => g.nextWindow (moves.get eq),?_⟩
  intro i cut hit
  have here := h.points (i+1) cut hit
  have idx : 1+(i+1) = 2+i := by omega
  rw [idx,supplied,shifts] at here
  have sent_ : (sent dir base pivot rest)[2+i]? = some (word cut.toUInt64) := by rw [sent,shifts,here]
  unfold Gate.nextArgs Gate.inputs
  have fit : i < jobs.length := by rw [←count]; exact (List.getElem?_eq_some_iff.mp hit).1
  rw [fetched (cuts ⟨i,fit⟩)]
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,entered sent_]

end Vive.Compiler.Correspondence.Tasks.Partition
