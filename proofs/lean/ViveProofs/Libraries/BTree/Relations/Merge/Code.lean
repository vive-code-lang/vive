-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Read

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Merge

open Resident.Stable.Scratch (retire)

def code (start_ read_ rank : String) : List Instr :=
  [.step (.set 12 (.lit 0)) 1 1,
   .step (.call start_ [] [0, 12, 6] []) 2 39,
   .step (.call start_ [] [1, 12, 7] []) 3 38,
   .step (.cmp .eq (.reg 2) (.lit 0)) 4 8,
   .step (.set 5 (.lit 1)) 5 5,
   .step (.drop 7) 6 6,
   .step (.drop 6) 7 7,
   .ret true,
   .step (.call read_ [] [0, 6, 8] []) 9 40,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 10 10,
   .step (.cmp .eq (.reg 3) (.lit 0)) 42 11,
   .step (.call read_ [] [1, 7, 9] []) 12 43,
   .step (.bin .sub 3 (.reg 3) (.lit 1)) 13 13,
   .step (.set 10 (.lit 1)) 14 14,
   .step (.call rank [] [8, 9, 10] []) 15 15,
   .step (.cmp .eq (.reg 10) (.lit 2)) 44 45,
   .jump 32,
   .step (.cmp .eq (.reg 10) (.reg 4)) 22 46,
   .step (.set 5 (.lit 0)) 19 19,
   .step (.drop 7) 20 20,
   .step (.drop 6) 21 21,
   .ret true,
   .step (.cmp .eq (.reg 2) (.lit 0)) 47 27,
   .step (.set 5 (.lit 1)) 24 24,
   .step (.drop 7) 25 25,
   .step (.drop 6) 26 26,
   .ret true,
   .step (.call read_ [] [0, 6, 8] []) 28 48,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 29 29,
   .step (.cmp .eq (.reg 4) (.lit 1)) 49 31,
   .jump 32,
   .jump 13,
   .jump 10,
   .step (.select .eq 11 (.reg 4) (.lit 0) (.lit 1) (.lit 0)) 34 34,
   .step (.set 5 (.reg 11)) 35 35,
   .step (.drop 7) 36 36,
   .step (.drop 6) 37 37,
   .ret true,
   .step (.drop 6) 39 39,
   .ret false,
   .step (.drop 7) 41 41,
   .jump 38,
   .step (.endLoans [8]) 33 33,
   .step (.endLoans [8]) 40 40,
   .step (.endLoans [9]) 16 16,
   .step (.endLoans [8]) 17 17,
   .step (.endLoans [9]) 18 18,
   .step (.endLoans [9]) 23 23,
   .step (.endLoans [9]) 40 40,
   .step (.endLoans [9]) 30 30]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  start_ : Target p
  read_ : Target p
  rank : Target p
  body : Body q (code start_.name read_.name rank.name) 7
  start_Job : Cursor.Open.Layout p start_.proc key false
  read_Job : Read.Layout p read_.proc
  rankJob : StructuralKeys.Related .order p rank.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let start_ ← target p q 1
  let read_ ← target p q 8
  let rank ← target p q 14
  let body ← body? q (code start_.name read_.name rank.name) 7
  return ⟨start_,read_,rank,body.down,
    ← Cursor.Open.inspect p start_.proc key false,
    ← Read.inspect p read_.proc,
    (← StructuralKeys.relate p rank.proc .order key).down⟩

def args (t : Trees) (w : Bool) (i j : Nat) (out : Option Bool) :=
  #[ref t.a.object,ref t.b.object,reg (count_ t.a i),reg (count_ t.b j),word (number w),wordOf out]

def base (t : Trees) (w : Bool) (i j : Nat) (s : Bank) :=
  (((((s.set 0 (ref t.a.object)).set 1 (ref t.b.object)).set 2 (reg (count_ t.a i))).set 3 (reg (count_ t.b j))).put 4 (number w)).set 5 none
def bank (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (s : Bank) :=
  ((base t w i j s).set 6 (some (path t.a i a))).set 7 (some (path t.b j b))
def pair_ (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (s : Bank) :=
  ((bank t w (i+1) (j+1) a b s).set 8 (ref (t.a.key i))).set 9 (ref (t.b.key j))
def first_ (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (s : Bank) :=
  ((bank t w (i+1) j a b s).set 8 (ref (t.a.key i))).set 9 none
def fresh (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (s : Bank) :=
  ((bank t w i j a b s).set 8 none).set 9 none

abbrev last_ (a b : Tape) (m : Memory) := retire a.path (retire b.path m)
def post (t : Trees) (w : Bool) (i j : Nat) (a b : Tape) (m : Memory) : Post :=
  fun ok vals mem => ∃ r s y, ok = true ∧ vals = args t w r s (some y) ∧ mem = last_ a b m ∧ answer (t.holds w i j) y

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {t : Trees} {w : Bool} {i j : Nat} {a b : Tape}

theorem transport (eq : t.holds w i j ↔ t.holds w l r) (one : a.path.Same u.path) (two : b.path.Same v.path)
    (spec : post t w l r u v m ok vals mem) : post t w i j a b m ok vals mem := by
  obtain ⟨x,y,good,rfl,rfl,after_,res⟩ := spec
  refine ⟨x,y,good,rfl,rfl,?_,res.trans eq.symm⟩
  rw [after_]; unfold last_; rw [sameRetire one,sameRetire two]

abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) (a b : Tape)
    (k : Nat) (s : Bank) := At p pol q 13 k m s (post t w i j a b m)

def Entry (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a i → Prepared t.b 0 b j → ∀ s, PC p q pol m t w i j a b 3 (fresh t w i j a b s)
def Need (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a (i+1) → Prepared t.b 0 b j → ∀ s, PC p q pol m t w i j a b 10 (first_ t w i j a b s)
def Compare (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a (i+1) → Prepared t.b 0 b (j+1) → ∀ s, PC p q pol m t w i j a b 13 (pair_ t w i j a b s)

theorem finish (right : q.code[pc]? = some (.step (.drop 7) leftPc leftPc))
    (left : q.code[leftPc]? = some (.step (.drop 6) done_ done_)) (stop : q.code[done_]? = some (.ret true))
    (res : answer (t.holds w i j) yes) (l r : Nat) (s : Bank) :
    PC p q pol m t w i j a b pc ((bank t w l r a b s).put 5 (number yes)) := by
  refine dropPath right t.b r b rfl ?_
  refine dropPath left t.a l a rfl ?_
  exact At.finish stop (args t w l r (some yes)) rfl ⟨l,r,yes,rfl,rfl,rfl,res⟩

end Merge

end Relations

end ViveProofs.Libraries.BTree
