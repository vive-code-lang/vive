-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Hint.Model

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Hint

def code : List Instr :=
  [.step (.scalar 5 (.project 2 ⟨false,[3]⟩)) 1 1,
   .step (.scalar 6 (.project 2 ⟨false,[4]⟩)) 2 2,
   .step (.scalar 7 (.project 2 ⟨false,[2]⟩)) 3 3,
   .step (.cmp .lt (.reg 7) (.lit 11)) 4 48,
   .step (.cmp .eq (.reg 7) (.lit 0)) 5 10,
   .step (.select .lt 8 (.reg 5) (.reg 6) (.reg 6) (.reg 5)) 6 6,
   .step (.bin .add 9 (.reg 5) (.reg 6)) 7 7,
   .step (.set 3 (.reg 8)) 8 8,
   .step (.set 4 (.reg 9)) 9 9,
   .ret true,
   .step (.cmp .eq (.reg 7) (.lit 1)) 11 15,
   .step (.select .lt 10 (.reg 5) (.reg 6) (.reg 5) (.reg 6)) 12 12,
   .step (.set 3 (.lit 0)) 13 13,
   .step (.set 4 (.reg 10)) 14 14,
   .ret true,
   .step (.cmp .eq (.reg 7) (.lit 2)) 17 16,
   .step (.cmp .eq (.reg 7) (.lit 6)) 17 22,
   .step (.select .lt 12 (.reg 5) (.reg 6) (.reg 5) (.reg 6)) 18 18,
   .step (.bin .sub 11 (.reg 5) (.reg 12)) 19 19,
   .step (.set 3 (.reg 11)) 20 20,
   .step (.set 4 (.reg 5)) 21 21,
   .ret true,
   .step (.cmp .eq (.reg 7) (.lit 3)) 23 27,
   .step (.bin .add 13 (.reg 5) (.reg 6)) 24 24,
   .step (.set 3 (.lit 0)) 25 25,
   .step (.set 4 (.reg 13)) 26 26,
   .ret true,
   .step (.cmp .eq (.reg 7) (.lit 4)) 28 31,
   .step (.set 3 (.lit 0)) 29 29,
   .step (.set 4 (.reg 5)) 30 30,
   .ret true,
   .step (.cmp .eq (.reg 7) (.lit 5)) 32 35,
   .step (.set 3 (.lit 0)) 33 33,
   .step (.set 4 (.reg 6)) 34 34,
   .ret true,
   .step (.cmp .eq (.reg 7) (.lit 7)) 36 39,
   .step (.set 3 (.lit 0)) 37 37,
   .step (.set 4 (.lit 0)) 38 38,
   .ret true,
   .step (.cmp .eq (.reg 7) (.lit 8)) 41 40,
   .step (.cmp .eq (.reg 7) (.lit 9)) 41 44,
   .step (.set 3 (.lit 1)) 42 42,
   .step (.set 4 (.lit 1)) 43 43,
   .ret true,
   .step (.cmp .eq (.reg 7) (.lit 10)) 45 48,
   .step (.set 3 (.reg 5)) 46 46,
   .step (.set 4 (.reg 5)) 47 47,
   .ret true,
   .step (.bin .sub 14 (.reg 5) (.lit 1)) 49 49,
   .step (.bin .sub 15 (.reg 5) (.lit 1)) 50 50,
   .step (.set 3 (.reg 14)) 51 51,
   .step (.set 4 (.reg 15)) 52 52,
   .ret true]

abbrev Layout (q : CheckedProc) := Body q code 11
def args (t : Trees) (c : State) (out : Option Limits) :=
  #[Shared.loan t.a,Shared.loan t.b,some (c.value t),out.map (fun v=>Value.word v.lo.toUInt64),out.map (fun v=>Value.word v.hi.toUInt64)]
def init (t : Trees) (c : State) := ((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (some (c.value t))
def prepared (t : Trees) (c : State) :=
  (((init t c).set 5 (reg c.a.n)).set 6 (reg c.b.n)).put 7 c.mode.word
abbrev ask (c : State) := bounds c.mode c.a.n c.b.n
def post (t : Trees) (c : State) (m : Memory) (out : Limits) : Post :=
  Post.exact true (args t c (some out)) m
abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (t : Trees) (m : Memory) (c : State) (i : Nat) (out : Limits) :=
  At p pol q 16 i m (prepared t c) (post t c m out)

theorem emit (lo : q.code[pc]? = some (.step (.set 3 a) i i))
    (hi : q.code[i]? = some (.step (.set 4 b) j j)) (done_ : q.code[j]? = some (.ret true))
    (first : readArg (packed 16 u) a = .ok out.lo.toUInt64)
    (second : readArg (packed 16 (Bank.set u 3 (reg out.lo))) b = .ok out.hi.toUInt64)
    (kept : Prefix (args t c (some out)) (packed 16 ((Bank.set u 3 (reg out.lo)).set 4 (reg out.hi)))) :
    At p pol q 16 pc m u (post t c m out) := by
  refine At.set lo _ first ?_
  refine At.set hi _ second ?_
  exact At.finish done_ _ kept ⟨rfl,rfl,rfl⟩

theorem largest (site : q.code[pc]? = some (.step (.select .lt i a b b a) y z))
    (low : l < UInt64.size) (high : r < UInt64.size)
    (one : readArg (packed n s) a = .ok l.toUInt64) (two : readArg (packed n s) b = .ok r.toUInt64)
    (next : At p pol q n y m (Bank.set s i (reg (max l r))) P) : At p pol q n pc m s P := by
  refine At.write site i _ ?_ next
  have cmp := Library.cmp_lt low high
  by_cases less : l < r
  · rw [Nat.max_eq_right (by omega)]
    simp [runOp,one,two,cmp,less,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
  · rw [Nat.max_eq_left (by omega)]
    simp [runOp,one,two,cmp,less,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

end Hint

end Algebra

end ViveProofs.Libraries.BTree
