-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Scan.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Find

def code (scan : String) : List Instr :=
  [.step (.set 4 (.reg 3)) 1 1,
   .step (.cmp .eq (.reg 4) (.lit 0)) 11 2,
   .step (.call scan [] [0, 1, 2, 4, 5, 6] []) 3 4,
   .ret true,
   .step (.bin .add 7 (.reg 4) (.lit 10)) 5 5,
   .step (.load 8 0 (.reg 7)) 6 7,
   .step (.cmp .eq (.reg 8) (.lit 0)) 7 8,
   .ret false,
   .step (.bin .add 9 (.reg 7) (.reg 5)) 9 9,
   .step (.load 4 0 (.reg 9)) 10 7,
   .jump 1,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  scan : Target p
  body : Body q (code scan.name) 3
  scanJob : Scan.Layout p scan.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let scan ← target p q 2
  let body ← body? q (code scan.name) 3
  return ⟨scan,body.down,
    ← Scan.inspect p scan.proc key⟩

def args (x : Needle v) (node pos : Nat) (hit : UInt64) := #[ref v.table,ref v.entries,ref x.needle,reg v.root,reg node,reg pos,word hit]
def base (x : Needle v) (a i : Nat) (hit : UInt64) (u : Bank) := ((Scan.base x v.root a i.toUInt64 u).put 6 hit)
def post (x : Needle v) (m : Memory) : Post := fun ok vals mem => ∃ a i hit, vals=args x a i hit ∧ m=mem ∧ Selected x ok a i hit
abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (x : Needle v) (a i : Nat) (hit : UInt64)
    (pc : Nat) (u : Bank) := At p pol q 10 pc m (base x a i hit u) (post x m)
def route (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (x : Needle v) (a l h : Nat) :=
  ∀ pos old, Window x l h → ∀ u, PC p q pol m x a pos old 1 u

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Needle v} {a l h : Nat} {t : Node v a l h} (g : Layout p q v.projection)
include g

theorem node (t : Node v a l h)
    (down : ∀ i hit, i ≤ t.count → below x t i → ∀ u, PC p q pol m x a i hit 4 u) : route p q pol m x a l h := by
  intro j old w s
  obtain ⟨_,ok,i,hit,ran,c⟩ := Scan.worker (pol:=pol) (m:=m) (t:=t) g.scanJob w j old
  refine testZero (g.body.site 1) (Nat.lt_trans t.base v.words) rfl
    (fun bad => (Nat.ne_of_gt t.addr_ bad).elim) (fun _ => ?_)
  refine At.call g.scan (g.body.site 2) (fun z => (z.set 5 (reg i)).put 6 hit) ran rfl
    (restore_pair rfl) ?_
  cases c with
  | child low win => exact At.rebase (down _ _ low win) rfl
  | found live eq =>
    let slot := (v.slot (t.rank i)).toUInt64
    exact At.finish (g.body.site 3) (args x a i slot) rfl ⟨a,i,slot,rfl,rfl,.found t live eq⟩

end Find

end Entry

end ViveProofs.Libraries.BTree
