-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Model
import ViveProofs.Libraries.BTree.Entry.RankKey

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Scan

def code (pick : String) : List Instr :=
  [.step (.set 4 (.lit 0)) 1 1,
   .step (.load 6 0 (.reg 3)) 2 3,
   .step (.cmp .eq (.reg 6) (.lit 0)) 3 4,
   .ret false,
   .step (.bin .add 7 (.reg 3) (.reg 6)) 5 5,
   .step (.set 8 (.lit 0)) 6 6,
   .step (.call pick [] [0, 1, 2, 7, 5, 8] []) 7 3,
   .step (.cmp .eq (.reg 8) (.lit 0)) 8 10,
   .step (.set 4 (.reg 6)) 9 9,
   .ret false,
   .step (.bin .sub 6 (.reg 6) (.lit 1)) 11 11,
   .step (.cmp .eq (.reg 8) (.lit 1)) 12 14,
   .step (.set 4 (.reg 6)) 13 13,
   .ret true,
   .step (.cmp .lt (.reg 4) (.reg 6)) 15 3,
   .step (.bin .add 9 (.reg 3) (.lit 1)) 16 16,
   .step (.bin .add 7 (.reg 9) (.reg 4)) 17 17,
   .step (.call pick [] [0, 1, 2, 7, 5, 8] []) 18 3,
   .step (.cmp .eq (.reg 8) (.lit 0)) 19 21,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 20 20,
   .jump 14,
   .step (.cmp .eq (.reg 8) (.lit 1)) 22 3,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  pick : Target p
  body : Body q (code pick.name) 4
  pickJob : RankKey.Layout p pick.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let pick ← target p q 6
  let body ← body? q (code pick.name) 4
  return ⟨pick,body.down,
    ← RankKey.inspect p pick.proc key⟩

def args (x : Needle v) (node pos : Nat) (hit : UInt64) := #[some v.table,some v.entries,ref x.needle,reg node,reg pos,word hit]
def base (x : Needle v) (node pos : Nat) (hit : UInt64) (u : Bank) :=
  (((((u.set 0 (some v.table)).set 1 (some v.entries)).set 2 (ref x.needle)).set 3 (reg node)).set 4 (reg pos)).put 5 hit
def midway (x : Needle v) (t : Node v a l h) (pos : Nat) (hit order : UInt64) (u : Bank) :=
  ((base x a pos hit u).set 6 (reg (t.count-1))).put 8 order
def post (x : Needle v) (t : Node v a l h) (m : Memory) : Post :=
  fun b vals mem => ∃ pos hit, vals = args x a pos hit ∧ m=mem ∧ Choice x t b pos hit
abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (x : Needle v) (t : Node v a l h)
    (k : Nat) (s : Bank) := At p pol q 10 k m s (post x t m)

theorem result {v : Arena} {x : Needle v} {t : Node v a l h} (site : q.code[pc]? = some (.ret ok)) (c : Choice x t ok pos hit) (u : Bank) :
    PC p q pol m x t pc (base x a pos hit u) := At.finish site (args x a pos hit) rfl ⟨pos,hit,rfl,rfl,c⟩


end Scan

end Entry

end ViveProofs.Libraries.BTree
