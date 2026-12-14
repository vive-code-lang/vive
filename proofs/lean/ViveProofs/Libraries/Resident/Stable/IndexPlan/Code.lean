-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Merge.Worker
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Prefix

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace IndexPlan

open IndexMerge (Reader withPolicy)

/-- The vector worker allocates both buffers. The slice caller supplies them. -/
def pc (policy : Bool) (i : Nat) := if policy then i else 4+i
def failurePC (policy : Bool) := if policy then 26 else 33

def code (policy : Bool) (combine : String) : List Instr :=
  let s := withPolicy policy
  let at_ := pc policy
  let step := fun (i : Nat) op => (.step op (at_ i) (at_ i) : Instr)
  let params := if policy then [0,1,2,3,8,9,12] else [0,1,2,7,8,11]
  (if policy then [] else
    [.step (.len 3 0) 1 1,
     .step (.alloc 1 (.reg 3)) 2 32,
     .step (.cmp .lt (.lit 1) (.reg 3)) 3 30,
     .step (.alloc 2 (.reg 3)) 4 31]) ++
  [step 1 (.set (s 5) (.lit 0)),
   .step (.cmp .lt (.reg (s 5)) (.reg (s 3))) (at_ 2) (at_ 5),
   .step (.store (s 1) (.reg (s 5)) (.reg (s 5))) (at_ 3) (failurePC policy),
   step 4 (.bin .add (s 5) (.reg (s 5)) (.lit 1)),
   .jump (at_ 1),
   step 6 (.set (s 6) (.lit 1)),
   step 7 (.set (s 7) (.lit 0)),
   .step (.cmp .lt (.reg (s 7)) (.reg (s 3))) (at_ 8) (at_ 17),
   step 9 (.bin .sub (s 9) (.reg (s 3)) (.reg (s 7))),
   step 10 (.select .lt (s 10) (.reg (s 6)) (.reg (s 9)) (.reg (s 6)) (.reg (s 9))),
   step 11 (.bin .add (s 8) (.reg (s 7)) (.reg (s 10))),
   step 12 (.bin .sub (s 12) (.reg (s 3)) (.reg (s 8))),
   step 13 (.select .lt (s 13) (.reg (s 6)) (.reg (s 12)) (.reg (s 6)) (.reg (s 12))),
   step 14 (.bin .add (s 11) (.reg (s 8)) (.reg (s 13))),
   .step (.call combine [] params []) (at_ 15) (failurePC policy),
   step 16 (.set (s 7) (.reg (s 11))),
   .jump (at_ 7),
   step 18 (.move (s 1) (s 4)),
   step 19 (.move (s 2) (s 1)),
   step 20 (.move (s 4) (s 2)),
   step 21 (.bin .sub (s 14) (.reg (s 3)) (.reg (s 6))),
   .step (.cmp .le (.reg (s 14)) (.reg (s 6))) (at_ 22) (at_ 23),
   .jump (at_ 25),
   step 24 (.bin .add (s 6) (.reg (s 6)) (.reg (s 6))),
   .jump (at_ 6)] ++
  (if policy then [.ret true, .ret false] else
    [.step (.drop 2) 30 30, .ret true, .step (.drop 1) 32 32, .ret false, .step (.drop 2) 34 34, .jump 31])

structure Layout (p : Checked) (q : CheckedProc) where
  target : Target p
  merge : Merge.Layout p target.proc
  body : Body q (code true target.name) 11

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let worker ← target p q 14
  let body ← body? q (code true worker.name) 11
  return ⟨worker,← Merge.inspect p worker.proc,body.down⟩

def args (w : Window) (a b : Indices) : Slots :=
  #[w.slice w.initial,w.policyRef,a.slot,b.slot,reg w.n]

def base (w : Reader policy) (a b : Indices) (s : Bank) :=
  let input := (s.set 0 w.data).set 1 w.extra
  let data := (input.set (w.offset 1) a.slot).set (w.offset 2) b.slot
  (data.set (w.offset 3) (reg w.n)).set (w.offset 4) none

def seed (w : Reader policy) (a b : Indices) (i : Nat) (s : Bank) := (base w a b s).set (w.offset 5) (reg i)
def pass (w : Reader policy) (a b : Indices) (width : Nat) (s : Bank) := (base w a b s).set (w.offset 6) (reg width)
def state (w : Reader policy) (a b : Indices) (width k : Nat) (s : Bank) := (pass w a b width s).set (w.offset 7) (reg k)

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

structure Setup (p : Checked) (q : CheckedProc) (w : Window) (a b : Indices) extends Layout p q where
  valid : w.Valid w.initial
  comparison : Compares Window.sharedArgs p merge.cmp.proc w
  length_a : w.n ≤ a.size
  length_b : w.n ≤ b.size

variable {policy : Bool} (w : Reader policy)

abbrev ordering := IndexMerge.ordering w
abbrev Written := Indices.Written (ordering w) w.n
abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (i : Nat) :=
  At p pol q (w.offset 15) (pc policy i)

/-- Both callers use the same two buffers until a comparison refuses
    or the final merge covers the input. Each caller settles them at its own exit. -/
structure Planner (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (a b : Indices) (P : Post) where
  length_a : w.n ≤ a.size
  length_b : w.n ≤ b.size
  target : Target p
  body : Body q (code policy target.name) (if policy then 11 else 13)
  cmp : Target p
  merge : Body target.proc (IndexMerge.code policy cmp.name) 6
  reads : IndexMerge.Compares w p cmp.proc pol m
  done : ∀ {src dst}, Matches a b src dst → Run (ordering w) src.map 0 w.n → ∀ s,
    PC w p pol q 25 m (base w src dst s) P
  refused : ∀ {src dst}, Matches a b src dst → w.mayRefuse → ∀ s,
    At p pol q (w.offset 15) (failurePC policy) m (base w src dst s) P

theorem Planner.site {w : Reader policy} (g : Planner w p pol q m a b P) (i : Nat) :
    q.code[pc policy i]? = (code policy g.target.name)[pc policy i]? := g.body.site _

def NextPass (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (a b : Indices) (P : Post) (width : Nat) :=
  ∀ src dst, Matches a b src dst → Runs (ordering w) src.map w.n width 0 → ∀ s,
    PC w p pol q 6 m (pass w src dst width s) P

def Sweep (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (a b : Indices) (P : Post) (width k : Nat) :=
  ∀ src dst, Matches a b src dst → Runs (ordering w) src.map w.n width k →
    Written w (width+width) k dst → ∀ s, PC w p pol q 7 m (state w src dst width k s) P

end IndexPlan

end ViveProofs.Libraries.Resident.Stable
