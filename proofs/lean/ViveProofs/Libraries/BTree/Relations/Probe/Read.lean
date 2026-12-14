-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Read

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Probe

def code (start_ read_ has : String) : List Instr :=
  [.step (.set 8 (.lit 0)) 1 1,
   .step (.call start_ [] [0, 8, 5] []) 2 16,
   .step (.cmp .eq (.reg 2) (.lit 0)) 12 3,
   .step (.call read_ [] [0, 5, 6] []) 4 15,
   .step (.clear 7) 5 5,
   .step (.call has [] [1, 6, 7] []) 17 17,
   .step (.cmp .eq (.reg 7) (.reg 3)) 10 7,
   .step (.set 4 (.lit 0)) 8 8,
   .step (.drop 5) 9 9,
   .ret true,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 11 11,
   .jump 2,
   .step (.set 4 (.lit 1)) 13 13,
   .step (.drop 5) 14 14,
   .ret true,
   .step (.drop 5) 16 16,
   .ret false,
   .step (.endLoans [6]) 6 6]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  start_ : Target p
  read_ : Target p
  has : Target p
  body : Body q (code start_.name read_.name has.name) 4
  start_Job : Cursor.Open.Layout p start_.proc key false
  read_Job : Read.Layout p read_.proc
  hasJob : Entry.Has.Layout p has.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let start_ ← target p q 1
  let read_ ← target p q 3
  let has ← target p q 5
  let body ← body? q (code start_.name read_.name has.name) 4
  return ⟨start_,read_,has,body.down,
    ← Cursor.Open.inspect p start_.proc key false,
    ← Read.inspect p read_.proc,
    ← Entry.Has.inspect p has.proc key⟩

def args (t : Trees) (w : Bool) (i : Nat) (ans : Option Bool) :=
  #[ref t.a.object,ref t.b.object,reg (count_ t.a i),word (number w),wordOf ans]

def base (t : Trees) (w : Bool) (i : Nat) (s : Bank) :=
  ((((s.set 0 (ref t.a.object)).set 1 (ref t.b.object)).set 2 (reg (count_ t.a i))).put 3 (number w)).set 4 none
def slot (t : Trees) (w : Bool) (i j : Nat) (c : Tape) (s : Bank) :=
  ((base t w i s).set 5 (some (path t.a j c))).set 6 none
def test (t : Trees) (w : Bool) (i : Nat) (d : Tape) (yes : Bool) (s : Bank) := (slot t w i (i+1) d s).put 7 (number yes)

theorem read (g : Layout p q t.a.projection) (h : Prepared t.a 0 c i) (lt : i < t.a.n)
    (follow : ∀ yes d, (yes = true ↔ t.appears i 0) → Prepared t.a 0 d (i+1) → c.path.Same d.path →
      ∀ b, At p pol q 9 6 m (test t w i d yes b) P) : At p pol q 9 3 m (slot t w i i c s) P := by
  obtain ⟨_,d,step,ok,same⟩ := Read.worker (m:=m) (pol:=pol) g.read_Job h lt
  obtain ⟨_,found,needle,hit⟩ := Read.membership (m:=m) (pol:=pol) t g.hasJob lt
  let val := path t.a (i+1) d
  refine At.call g.read_ (g.body.site 3) (fun b => (b.set 5 (some val)).set 6 (ref (t.a.key i))) step rfl
    (restore_pair rfl) ?_
  refine At.clear (g.body.site 4) 7 rfl ?_
  refine At.call g.has (g.body.site 5) (·.put 7 (number found)) needle rfl (restore_set rfl) ?_
  refine At.clear (g.body.site 17) 6 rfl ?_
  exact At.rebase (follow found d hit ok same) rfl

end Probe

end Relations

end ViveProofs.Libraries.BTree
