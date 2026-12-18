-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Scan

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal Scan

namespace Merge

open Resident.Stable.Scratch (retire)

def code (start_ read_ rank : String) : List Instr :=
  [.step (.set 9 (.lit 0)) 1 1,
   .step (.call start_ [] [0, 9, 4] []) 2 32,
   .step (.call start_ [] [1, 9, 5] []) 3 31,
   .step (.call read_ [] [0, 4, 6] []) 8 4,
   .step (.scalar 3 (.boolSet true)) 5 5,
   .step (.drop 5) 6 6,
   .step (.drop 4) 7 7,
   .ret true,
   .step (.call read_ [] [1, 5, 7] []) 9 33,
   .step (.set 8 (.lit 1)) 10 10,
   .step (.call rank [] [6, 7, 8] []) 11 11,
   .step (.cmp .eq (.reg 8) (.lit 2)) 34 35,
   .jump 26,
   .step (.cmp .eq (.reg 8) (.reg 2)) 18 36,
   .step (.scalar 3 (.boolSet false)) 15 15,
   .step (.drop 5) 16 16,
   .step (.drop 4) 17 17,
   .ret true,
   .step (.call read_ [] [0, 4, 6] []) 23 37,
   .step (.scalar 3 (.boolSet true)) 20 20,
   .step (.drop 5) 21 21,
   .step (.drop 4) 22 22,
   .ret true,
   .step (.cmp .eq (.reg 2) (.lit 1)) 38 25,
   .jump 26,
   .jump 9,
   .jump 8,
   .step (bitTest 3 2 false) 28 28,
   .step (.drop 5) 29 29,
   .step (.drop 4) 30 30,
   .ret true,
   .step (.drop 4) 32 32,
   .ret false,
   .step (.endLoans [6]) 27 27,
   .step (.endLoans [7]) 12 12,
   .step (.endLoans [6]) 13 13,
   .step (.endLoans [7]) 14 14,
   .step (.endLoans [7]) 19 19,
   .step (.endLoans [7]) 24 24]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  start_ : Target p
  read_ : Target p
  rank : Target p
  body : Body q (code start_.name read_.name rank.name) 6
  start_Job : Cursor.Open.Layout p start_.proc key false
  read_Job : Read.Layout p read_.proc
  rankJob : StructuralKeys.Related .order p rank.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let start_ ← target p q 1
  let read_ ← target p q 3
  let rank ← target p q 10
  let body ← body? q (code start_.name read_.name rank.name) 6
  return ⟨start_,read_,rank,body.down,
    ← Cursor.Open.inspect p start_.proc key false,
    ← Read.inspect p read_.proc,
    (← StructuralKeys.relate p rank.proc .order key).down⟩

def bank (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (s : Bank) :=
  ((base t w s).set 4 (some (path t.a i a))).set 5 (some (path t.b j b))
def pair_ (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (s : Bank) :=
  ((bank t w (i+1) (j+1) a b s).set 6 (ref (t.a.key i))).set 7 (ref (t.b.key j))
def first_ (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (s : Bank) :=
  ((bank t w (i+1) j a b s).set 6 (ref (t.a.key i))).set 7 none
def fresh (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (s : Bank) :=
  ((bank t w i j a b s).set 6 none).set 7 none

abbrev last_ (a b : Tape) (m : Memory) := retire a.path (retire b.path m)
def post (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (m : Memory) : Post :=
  fun ok vals mem => ∃ y, ok = true ∧ vals = args t w (some y) ∧ mem = last_ a b m ∧ answer (t.holds w i j) y

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {t : Trees} {w : Bool} {i j : Nat} {a b : Tape}

theorem transport (eq : t.holds w i j ↔ t.holds w l r) (one : a.path.Same u.path) (two : b.path.Same v.path)
    (spec : post t w l r u v m ok vals mem) : post t w i j a b m ok vals mem := by
  obtain ⟨good,rfl,rfl,after_,res⟩ := spec
  refine ⟨good,rfl,rfl,?_,res.trans eq.symm⟩
  rw [after_]; unfold last_; rw [sameRetire one,sameRetire two]

abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) (a b : Tape)
    (k : Nat) (s : Bank) := At p pol q 10 k m s (post t w i j a b m)

def Entry (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a i → Prepared t.b 0 b j → ∀ s, PC p q pol m t w i j a b 3 (fresh t w i j a b s)
def Need (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a (i+1) → Prepared t.b 0 b j → ∀ s, PC p q pol m t w i j a b 8 (first_ t w i j a b s)
def Compare (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a (i+1) → Prepared t.b 0 b (j+1) → ∀ s, PC p q pol m t w i j a b 9 (pair_ t w i j a b s)

theorem finish (right : q.code[pc]? = some (.step (.drop 5) leftPc leftPc))
    (left : q.code[leftPc]? = some (.step (.drop 4) done_ done_)) (stop : q.code[done_]? = some (.ret true))
    (res : answer (t.holds w i j) yes) (l r : Nat) (s : Bank) :
    PC p q pol m t w i j a b pc ((bank t w l r a b s).put 3 (number yes)) := by
  refine dropPath right t.b r b rfl ?_
  refine dropPath left t.a l a rfl ?_
  exact At.finish stop (args t w (some yes)) rfl ⟨yes,rfl,rfl,rfl,res⟩

end Merge

end Relations

end ViveProofs.Libraries.BTree
