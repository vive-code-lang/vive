-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Read

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Probe

def code (start_ read_ pick : String) : List Instr :=
  [.step (.set 8 (.lit 0)) 1 1,
   .step (.call start_ [] [0, 8, 5] []) 2 17,
   .step (.cmp .eq (.reg 2) (.lit 0)) 13 3,
   .step (.call read_ [] [0, 5, 6] []) 4 16,
   .step (.call pick [] [1, 6, 7] []) 18 20,
   .step (.set 9 (.lit 1)) 6 6,
   .jump 8,
   .step (.set 9 (.lit 0)) 8 8,
   .step (.cmp .eq (.reg 9) (.reg 3)) 9 11,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 10 10,
   .jump 2,
   .step (.set 4 (.lit 0)) 12 12,
   .jump 14,
   .step (.set 4 (.lit 1)) 14 14,
   .step (.drop 5) 15 15,
   .ret true,
   .step (.drop 5) 17 17,
   .ret false,
   .step (.endLoans [6, 7]) 19 19,
   .jump 5,
   .step (.endLoans [6]) 21 21,
   .jump 7]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  start_ : Target p
  read_ : Target p
  pick : Target p
  body : Body q (code start_.name read_.name pick.name) 5
  start_Job : Cursor.Open.Layout p start_.proc key false
  read_Job : Read.Layout p read_.proc
  pickJob : GetPair.Layout p pick.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let start_ ← target p q 1
  let read_ ← target p q 3
  let pick ← target p q 4
  let body ← body? q (code start_.name read_.name pick.name) 5
  return ⟨start_,read_,pick,body.down,
    ← Cursor.Open.inspect p start_.proc key false,
    ← Read.inspect p read_.proc,
    ← GetPair.inspect p pick.proc key⟩

def args (t : Trees) (w : Bool) (i : Nat) (ans : Option Bool) :=
  #[ref t.a.object,ref t.b.object,reg (count_ t.a i),word (number w),wordOf ans]

def base (t : Trees) (w : Bool) (i : Nat) (s : Bank) :=
  ((((s.set 0 (ref t.a.object)).set 1 (ref t.b.object)).set 2 (reg (count_ t.a i))).put 3 (number w)).set 4 none
def slot (t : Trees) (w : Bool) (i j : Nat) (c : Tape) (s : Bank) :=
  ((((base t w i s).set 5 (some (path t.a j c))).set 6 none).set 7 none)
def test (t : Trees) (w : Bool) (i : Nat) (d : Tape) (yes : Bool) (s : Bank) := (slot t w i (i+1) d s).put 9 (number yes)

theorem read (g : Layout p q t.a.projection) (h : Prepared t.a 0 c i) (lt : i < t.a.n)
    (follow : ∀ yes d, (yes = true ↔ t.appears i 0) → Prepared t.a 0 d (i+1) → c.path.Same d.path →
      ∀ b, At p pol q 10 8 m (test t w i d yes b) P) : At p pol q 10 3 m (slot t w i i c s) P := by
  obtain ⟨_,d,step,ok,same⟩ := Read.worker (m:=m) (pol:=pol) g.read_Job h lt
  obtain ⟨_,found,needle,hit⟩ := Read.find (m:=m) (pol:=pol) t g.pickJob lt
  let val := path t.a (i+1) d
  refine At.call g.read_ (g.body.site 3) (fun b => (b.set 5 (some val)).set 6 (ref (t.a.key i))) step rfl
    (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
  refine At.call g.pick (g.body.site 4) (·.set 7 (binding t.b.toStore found)) needle rfl
    (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  cases found with
  | none =>
    refine At.clear (g.body.site 20) 6 rfl (At.jump (g.body.site 21) ?_)
    refine At.write (g.body.site 7) 9 0 rfl ?_
    exact At.rebase (follow false d hit ok same) rfl
  | some j =>
    refine At.advance (g.body.site 18) (ok:=true) (t:=slot t w i (i+1) d s) (after:=m) rfl (At.jump (g.body.site 19) ?_)
    refine At.write (g.body.site 5) 9 1 rfl (At.jump (g.body.site 6) ?_)
    exact follow true d hit ok same s

end Probe

end Relations

end ViveProofs.Libraries.BTree
