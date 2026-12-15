-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Model
import ViveProofs.Libraries.BTree.Locate

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Scan

def code (pick locate : String) : List Instr :=
  [.step (.set 6 (.reg 4)) 1 1,
   .step (.load 4 0 (.reg 3)) 2 3,
   .step (.cmp .eq (.reg 4) (.lit 0)) 3 4,
   .ret false,
   .step (.cmp .eq (.reg 6) (.lit 0)) 14 5,
   .step (.bin .add 8 (.reg 3) (.reg 4)) 6 6,
   .step (.load 7 0 (.reg 8)) 7 3,
   .step (.call pick [] [1, 2, 7, 9] []) 8 3,
   .step (.cmp .eq (.reg 9) (.lit 0)) 9 10,
   .ret false,
   .step (.bin .sub 4 (.reg 4) (.lit 1)) 11 11,
   .step (.cmp .eq (.reg 9) (.lit 1)) 12 14,
   .step (.set 5 (.reg 7)) 13 13,
   .ret true,
   .step (.call locate [] [0, 1, 2, 3, 4, 10, 11] []) 15 3,
   .step (.set 4 (.reg 10)) 16 16,
   .step (.scalar 12 (.wordOfBool 11)) 17 17,
   .step (.cmp .lt (.lit 0) (.reg 12)) 18 3,
   .step (.bin .add 13 (.reg 3) (.lit 1)) 19 19,
   .step (.bin .add 14 (.reg 13) (.reg 10)) 20 20,
   .step (.load 5 0 (.reg 14)) 21 3,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  pick : Target p
  locate : Target p
  body : Body q (code pick.name locate.name) 9
  pickJob : RankKey.Layout p pick.proc key
  locateJob : Locate.Layout p locate.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let pick ← target p q 7
  let locate ← target p q 14
  let body ← body? q (code pick.name locate.name) 9
  return ⟨pick,locate,body.down,← RankKey.inspect p pick.proc key,← Locate.inspect p locate.proc key⟩

def args (x : Needle v) (node pos : Nat) (hit : Option UInt64) := #[ref v.table,ref v.entries,ref x.needle,reg node,reg pos,hit.map Value.word]
def base (x : Needle v) (node pos : Nat) (hit : Option UInt64) (u : Bank) :=
  (((((u.set 0 (ref v.table)).set 1 (ref v.entries)).set 2 (ref x.needle)).set 3 (reg node)).set 4 (reg pos)).set 5 (hit.map Value.word)
def post (x : Needle v) (t : Node v a l h) (m : Memory) : Post :=
  fun b vals mem => ∃ pos hit, vals = args x a pos hit ∧ b=hit.isSome ∧ m=mem ∧ Choice x t pos hit
abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (x : Needle v) (t : Node v a l h)
    (k : Nat) (s : Bank) := At p pol q 15 k m s (post x t m)

theorem result {v : Arena} {x : Needle v} {t : Node v a l h} {hit : Option UInt64}
    (c : Choice x t pos hit) (site : q.code[pc]? = some (.ret hit.isSome)) (u : Bank) :
    PC p q pol m x t pc (base x a pos hit u) := At.finish site (args x a pos hit) rfl ⟨pos,hit,rfl,rfl,rfl,c⟩

end Scan

end Entry

end ViveProofs.Libraries.BTree
