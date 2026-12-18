-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Scan

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal Scan

namespace Probe

def code (start_ read_ has : String) : List Instr :=
  [.step (.set 8 (.lit 0)) 1 1,
   .step (.call start_ [] [0, 8, 4] []) 2 14,
   .step (.call read_ [] [0, 4, 5] []) 3 11,
   .step (.clear 6) 4 4,
   .step (.call has [] [1, 5, 6] []) 15 15,
   .step (.scalar 7 (.wordOfBool 6)) 6 6,
   .step (.cmp .eq (.reg 7) (.reg 2)) 10 7,
   .step (.scalar 3 (.boolSet false)) 8 8,
   .step (.drop 4) 9 9,
   .ret true,
   .jump 2,
   .step (.scalar 3 (.boolSet true)) 12 12,
   .step (.drop 4) 13 13,
   .ret true,
   .ret false,
   .step (.endLoans [5]) 5 5]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  start_ : Target p
  read_ : Target p
  has : Target p
  body : Body q (code start_.name read_.name has.name) 5
  start_Job : Cursor.Open.Layout p start_.proc key false
  read_Job : Read.Layout p read_.proc
  hasJob : Entry.Has.Layout p has.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let start_ ← target p q 1
  let read_ ← target p q 2
  let has ← target p q 4
  let body ← body? q (code start_.name read_.name has.name) 5
  return ⟨start_,read_,has,body.down,
    ← Cursor.Open.inspect p start_.proc key false,
    ← Read.inspect p read_.proc,
    ← Entry.Has.inspect p has.proc key⟩

def slot (t : Trees) (w : Bool) (i : Nat) (c : Tape) (s : Bank) :=
  ((base t w s).set 4 (some (path t.a i c))).set 5 none

def test (t : Trees) (w : Bool) (i : Nat) (d : Tape) (yes : Bool) (s : Bank) :=
  (slot t w (i+1) d s).put 6 (number yes)

theorem read (g : Layout p q t.a.projection) (h : Prepared t.a 0 c i) (lt : i < t.a.n)
    (follow : ∀ yes d, (yes = true ↔ t.appears i 0) → Prepared t.a 0 d (i+1) → c.path.Same d.path →
      ∀ b, At p pol q 9 5 m (test t w i d yes b) P) : At p pol q 9 2 m (slot t w i c s) P := by
  obtain ⟨_,d,step,ok,same⟩ := Read.worker (m:=m) (pol:=pol) g.read_Job h lt
  obtain ⟨_,found,needle,hit⟩ := Read.membership (m:=m) (pol:=pol) t g.hasJob lt
  let val := path t.a (i+1) d
  refine At.call g.read_ (g.body.site 2) (fun b => (b.set 4 (some val)).set 5 (ref (t.a.key i))) step rfl
    (restore_pair rfl) ?_
  refine At.clear (g.body.site 3) 6 rfl ?_
  refine At.call g.has (g.body.site 4) (·.put 6 (number found)) needle rfl (restore_set rfl) ?_
  refine At.clear (g.body.site 15) 5 rfl ?_
  exact At.rebase (follow found d hit ok same) rfl

end Probe

end Relations

end ViveProofs.Libraries.BTree
