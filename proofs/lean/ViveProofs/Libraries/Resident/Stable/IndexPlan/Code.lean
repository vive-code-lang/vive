-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Merge.Worker
import ViveProofs.Libraries.Resident.Stable.Model.Passes

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace IndexPlan

def code (combine : String) : List Instr :=
  [.step (.set 12 (.reg 4)) 1 1,
   .step (.set 6 (.lit 0)) 2 2,
   .step (.cmp .lt (.reg 6) (.reg 4)) 3 6,
   .step (.store 2 (.reg 6) (.reg 6)) 4 26,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 5 5,
   .jump 2,
   .step (.set 7 (.lit 1)) 7 7,
   .step (.set 8 (.lit 0)) 8 8,
   .step (.cmp .lt (.reg 8) (.reg 4)) 9 18,
   .step (.bin .sub 9 (.reg 4) (.reg 8)) 10 10,
   .step (.select .lt 10 (.reg 7) (.reg 9) (.reg 7) (.reg 9)) 11 11,
   .step (.bin .add 10 (.reg 8) (.reg 10)) 12 12,
   .step (.bin .sub 9 (.reg 4) (.reg 10)) 13 13,
   .step (.select .lt 11 (.reg 7) (.reg 9) (.reg 7) (.reg 9)) 14 14,
   .step (.bin .add 11 (.reg 10) (.reg 11)) 15 15,
   .step (.call combine [] [0, 1, 2, 3, 8, 10, 11] []) 16 26,
   .step (.set 8 (.reg 11)) 17 17,
   .jump 8,
   .step (.move 2 5) 19 19,
   .step (.move 3 2) 20 20,
   .step (.move 5 3) 21 21,
   .step (.bin .sub 9 (.reg 4) (.reg 7)) 22 22,
   .step (.cmp .lt (.reg 7) (.reg 9)) 23 25,
   .step (.bin .add 7 (.reg 7) (.reg 7)) 24 24,
   .jump 7,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  target : Target p
  merge : Merge.Layout p target.proc
  body : Body q (code target.name) 8

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let worker ← target p q 15
  let body ← body? q (code worker.name) 8
  return ⟨worker,← Merge.inspect p worker.proc,body.down⟩

def args (w : Window) (a b : Indices) : Slots :=
  #[w.slice w.initial,w.policyRef,a.slot,b.slot,reg w.n]

def base (w : Window) (a b : Indices) (s : Bank) :=
  let data := (((s.set 0 (w.slice w.initial)).set 1 w.policyRef).set 2 a.slot).set 3 b.slot
  (data.set 4 (reg w.n)).set 5 none

def seed (w : Window) (a b : Indices) (i : Nat) (s : Bank) := (base w a b s).set 6 (reg i)
def pass (w : Window) (a b : Indices) (width : Nat) (s : Bank) := (base w a b s).set 7 (reg width)
def state (w : Window) (a b : Indices) (width k : Nat) (s : Bank) := (pass w a b width s).set 8 (reg k)

def Matches (a b c d : Indices) := (a.Same c ∧ b.Same d) ∨ (a.Same d ∧ b.Same c)

theorem Matches.same (a b : Indices) : Matches a b a b := .inl ⟨.refl _,.refl _⟩

theorem Matches.flip (h : Matches a b c d) : Matches a b d c := Or.symm h

theorem Matches.change (h : Matches a b c d) (u : c.Same c') (v : d.Same d') : Matches a b c' d' := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ⟨a.trans u,b.trans v⟩
  · exact .inr ⟨a.trans v,b.trans u⟩

theorem Matches.size (h : Matches a b c d) (x : n ≤ a.size) (y : n ≤ b.size) : n ≤ c.size ∧ n ≤ d.size := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a.size,b.size] <;> omega

structure Response (w : Window) (a b c d : Indices) (ok : Bool) : Prop where
  buffers : Matches a b c d
  sorted : ok = true → Run (Merge.ordering w) c.map 0 w.n
  refused : ok = false → w.mayRefuse

def result (w : Window) (a b : Indices) (m : Memory) : Post := fun ok out final_ =>
  ∃ c d, out = args w c d ∧ final_ = m ∧ Response w a b c d ok

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 13

structure Setup (p : Checked) (q : CheckedProc) (w : Window) (a b : Indices) extends Layout p q where
  valid : w.Valid w.initial
  comparison : Compares Window.sharedArgs p merge.cmp.proc w
  length_a : w.n ≤ a.size
  length_b : w.n ≤ b.size

/-- The output is filled up to k. If the rest is later filled with
    sorted runs, the prefix already joins them into a completed pass. -/
def Written (w : Window) (width k : Nat) (dst : Indices) :=
  ∀ end_, Indices.Changed k w.n dst end_ → Runs (Merge.ordering w) end_.map w.n width k →
    Runs (Merge.ordering w) end_.map w.n width 0

theorem Written.initial : Written w width 0 dst := fun _ _ r => r

theorem Written.completed {w : Window} (h : Written w width w.n dst) : Runs (Merge.ordering w) dst.map w.n width 0 :=
  h dst .refl .done

theorem Written.extend (h : Written w width k dst) (active : k < w.n) (change : Indices.Changed k (edge k width w.n) dst mid)
    (merged : Run (Merge.ordering w) mid.map k (edge k width w.n)) : Written w width (edge k width w.n) mid := by
  intro end_ update tail
  apply h end_ ((change.extend (Nat.le_refl _) Edge.upper).trans
    (update.extend (Edge.lower (Nat.le_of_lt active)) (Nat.le_refl _)))
  exact .more active (update.before merged) tail

def NextPass (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (w : Window) (a b : Indices) (width : Nat) :=
  ∀ src dst, Matches a b src dst → Runs (Merge.ordering w) src.map w.n width 0 → ∀ s,
    PC p pol q 7 m (pass w src dst width s) (result w a b m)

def Sweep (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (w : Window) (a b : Indices) (width k : Nat) :=
  ∀ src dst, Matches a b src dst → Runs (Merge.ordering w) src.map w.n width k →
    Written w (width+width) k dst → ∀ s, PC p pol q 8 m (state w src dst width k s) (result w a b m)

end IndexPlan

end ViveProofs.Libraries.Resident.Stable
