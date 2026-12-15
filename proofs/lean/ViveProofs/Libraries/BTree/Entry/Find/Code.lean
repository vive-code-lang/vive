-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Scan.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Find

def code (scan : String) : List Instr :=
  [.step (.cmp .eq (.reg 3) (.lit 0)) 1 4,
   .step (.set 4 (.lit 0)) 2 2,
   .step (.set 5 (.lit 0)) 3 3,
   .ret false,
   .step (.set 4 (.reg 3)) 5 5,
   .step (.set 5 (.lit 1)) 6 6,
   .step (.call scan [] [0, 1, 2, 4, 5, 6] []) 7 8,
   .ret true,
   .step (.bin .add 7 (.reg 4) (.lit 10)) 9 9,
   .step (.load 8 0 (.reg 7)) 10 3,
   .step (.cmp .eq (.reg 8) (.lit 0)) 11 12,
   .ret false,
   .step (.bin .add 9 (.reg 7) (.reg 5)) 13 13,
   .step (.load 4 0 (.reg 9)) 14 3,
   .jump 6]

abbrev Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Delegate p q code 3 (Scan.Layout p · key)

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  delegate p q 6 code 3 (Scan.inspect p · key)

def input (x : Needle v) := #[ref v.table,ref v.entries,ref x.needle,reg v.root,none,none,none]
def args (x : Needle v) (a i : Nat) (hit : Option UInt64) :=
  #[ref v.table,ref v.entries,ref x.needle,reg v.root,reg a,reg i,hit.map Value.word]
def base (x : Needle v) (s : Bank) :=
  (((s.set 0 (ref v.table)).set 1 (ref v.entries)).set 2 (ref x.needle)).set 3 (reg v.root)
def post (x : Needle v) (m : Memory) : Post :=
  fun ok vals mem => ∃ a i hit, vals=args x a i hit ∧ ok=hit.isSome ∧ mem=m ∧ Selected x a i hit
abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (x : Needle v) (a i pc : Nat) (u : Bank) :=
  At p pol q 10 pc m ((((base x u).set 4 (reg a)).set 5 (reg i)).set 6 none) (post x m)
def route (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (x : Needle v) (a l h : Nat) :=
  ∀ pos, Window x l h → ∀ u, PC p q pol m x a pos 6 u

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Needle v} {a l h : Nat} {t : Node v a l h} (g : Layout p q v.projection)
include g

theorem node (t : Node v a l h)
    (down : ∀ i, i ≤ t.count → below x t i → ∀ u, PC p q pol m x a i 8 u) : route p q pol m x a l h := by
  intro j w s
  obtain ⟨_,i,hit,ran,c⟩ := Scan.worker (pol:=pol) (m:=m) (t:=t) g.inner w j
  refine At.call g.target (g.body.site 6) (fun z => (z.set 5 (reg i)).set 6 (hit.map Value.word)) ran rfl
    (restore_pair rfl) ?_
  cases c with
  | child low win => exact At.rebase (down _ low win) rfl
  | found live eq =>
    let slot := some (v.slot (t.rank i)).toUInt64
    exact At.finish (g.body.site 7) (args x a i slot) rfl ⟨a,i,slot,rfl,rfl,rfl,.found t live eq⟩

end Find

end Entry

end ViveProofs.Libraries.BTree
