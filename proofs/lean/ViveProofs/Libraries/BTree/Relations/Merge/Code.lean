-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Read

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Merge

open Resident.Stable.Scratch (retire)

def code (start_ read_ rank : String) : List Instr :=
  [.step (.set 11 (.lit 0)) 1 1,
   .step (.call start_ [] [0, 11, 6] []) 2 32,
   .step (.call start_ [] [1, 11, 7] []) 3 31,
   .step (.cmp .eq (.reg 2) (.lit 0)) 23 4,
   .step (.call read_ [] [0, 6, 8] []) 5 30,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 6 6,
   .step (.cmp .eq (.reg 3) (.lit 0)) 33 7,
   .step (.call read_ [] [1, 7, 9] []) 8 35,
   .step (.bin .sub 3 (.reg 3) (.lit 1)) 9 9,
   .step (.set 10 (.lit 1)) 10 10,
   .step (.call rank [] [8, 9, 10] []) 11 11,
   .step (.cmp .eq (.reg 10) (.lit 0)) 37 39,
   .step (.cmp .eq (.reg 4) (.lit 1)) 41 13,
   .step (.cmp .eq (.reg 2) (.lit 0)) 43 14,
   .step (.call read_ [] [0, 6, 8] []) 15 45,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 16 16,
   .jump 9,
   .jump 23,
   .jump 25,
   .step (.cmp .eq (.reg 10) (.lit 1)) 47 20,
   .jump 6,
   .step (.cmp .eq (.reg 4) (.lit 1)) 3 25,
   .step (.cmp .eq (.reg 4) (.lit 1)) 25 23,
   .step (.set 5 (.lit 1)) 24 24,
   .jump 26,
   .step (.set 5 (.lit 0)) 26 26,
   .step (.drop 7) 27 27,
   .step (.drop 6) 28 28,
   .ret true,
   .jump 30,
   .step (.drop 7) 31 31,
   .step (.drop 6) 32 32,
   .ret false,
   .step (.endLoans [8]) 34 34,
   .jump 22,
   .step (.endLoans [8]) 36 36,
   .jump 29,
   .step (.endLoans [8]) 38 38,
   .jump 12,
   .step (.endLoans [9]) 40 40,
   .jump 19,
   .step (.endLoans [9]) 42 42,
   .jump 18,
   .step (.endLoans [9]) 44 44,
   .jump 17,
   .step (.endLoans [9]) 46 46,
   .jump 30,
   .step (.endLoans [8]) 48 48,
   .jump 21]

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
  let read_ ← target p q 4
  let rank ← target p q 10
  let body ← body? q (code start_.name read_.name rank.name) 6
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
    (k : Nat) (s : Bank) := At p pol q 12 k m s (post t w i j a b m)

def Entry (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a i → Prepared t.b 0 b j → ∀ s, PC p q pol m t w i j a b 3 (fresh t w i j a b s)
def Need (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a (i+1) → Prepared t.b 0 b j → ∀ s, PC p q pol m t w i j a b 6 (first_ t w i j a b s)
def Compare (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a (i+1) → Prepared t.b 0 b (j+1) → ∀ s, PC p q pol m t w i j a b 9 (pair_ t w i j a b s)

theorem finish (g : Layout p q key) (res : answer (t.holds w i j) yes) (l r : Nat) (s : Bank) :
    PC p q pol m t w i j a b (if yes then 23 else 25) (bank t w l r a b s) := by
  have done_ : PC p q pol m t w i j a b 26 ((bank t w l r a b s).put 5 (number yes)) := by
    refine dropPath (g.body.site 26) t.b r b rfl ?_
    refine dropPath (g.body.site 27) t.a l a rfl ?_
    exact At.finish (g.body.site 28) (args t w l r (some yes)) rfl ⟨l,r,yes,rfl,rfl,rfl,res⟩
  cases yes
  · exact At.write (g.body.site 25) 5 0 rfl done_
  · exact At.write (g.body.site 23) 5 1 rfl (At.jump (g.body.site 24) done_)

theorem finishTrue (g : Layout p q key) (yes : t.holds w i j) (l r : Nat) (s : Bank) :
    PC p q pol m t w i j a b 23 (bank t w l r a b s) :=
  finish g (yes:=true) ⟨fun _ => yes,fun _ => rfl⟩ l r s

theorem finishFalse (g : Layout p q key) (no : ¬ t.holds w i j) (l r : Nat) (s : Bank) :
    PC p q pol m t w i j a b 25 (bank t w l r a b s) :=
  finish g (yes:=false) (by simp [answer,no]) l r s

end Merge

end Relations

end ViveProofs.Libraries.BTree
