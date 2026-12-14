-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Model
import ViveProofs.Libraries.BTree.Locate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Scan

def code (pick locate : String) : List Instr :=
  [.step (.load 4 0 (.reg 3)) 1 2,
   .step (.cmp .eq (.reg 4) (.lit 0)) 2 3,
   .ret false,
   .step (.bin .add 6 (.reg 3) (.reg 4)) 4 4,
   .step (.set 7 (.lit 0)) 5 5,
   .step (.call pick [] [0, 1, 2, 6, 5, 7] []) 6 2,
   .step (.cmp .eq (.reg 7) (.lit 0)) 7 8,
   .ret false,
   .step (.bin .sub 4 (.reg 4) (.lit 1)) 9 9,
   .step (.cmp .eq (.reg 7) (.lit 1)) 10 11,
   .ret true,
   .step (.set 8 (.reg 4)) 12 12,
   .step (.call locate [] [0, 1, 2, 3, 8, 4, 5, 9] []) 13 2,
   .step (.scalar 10 (.wordOfBool 9)) 14 14,
   .step (.cmp .lt (.lit 0) (.reg 10)) 15 2,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  pick : Target p
  locate : Target p
  body : Body q (code pick.name locate.name) 5
  pickJob : RankKey.Layout p pick.proc key
  locateJob : Locate.Layout p locate.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let pick ← target p q 5
  let locate ← target p q 12
  let body ← body? q (code pick.name locate.name) 5
  return ⟨pick,locate,body.down,← RankKey.inspect p pick.proc key,← Locate.inspect p locate.proc key⟩

def args (x : Needle v) (node pos : Nat) (hit : UInt64) := #[ref v.table,ref v.entries,ref x.needle,reg node,reg pos,word hit]
def base (x : Needle v) (node pos : Nat) (hit : UInt64) (u : Bank) :=
  (((((u.set 0 (ref v.table)).set 1 (ref v.entries)).set 2 (ref x.needle)).set 3 (reg node)).set 4 (reg pos)).put 5 hit
def post (x : Needle v) (t : Node v a l h) (m : Memory) : Post :=
  fun b vals mem => ∃ pos hit, vals = args x a pos hit ∧ m=mem ∧ Choice x t b pos hit
abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (x : Needle v) (t : Node v a l h)
    (k : Nat) (s : Bank) := At p pol q 11 k m s (post x t m)

theorem result {v : Arena} {x : Needle v} {t : Node v a l h} (site : q.code[pc]? = some (.ret ok)) (c : Choice x t ok pos hit) (u : Bank) :
    PC p q pol m x t pc (base x a pos hit u) := At.finish site (args x a pos hit) rfl ⟨pos,hit,rfl,rfl,c⟩


end Scan

end Entry

end ViveProofs.Libraries.BTree
