-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Hint.Model
import ViveProofs.Libraries.BTree.Algebra.Next.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Hint

def code : List Instr :=
  [.step (.unpack 2 [5, 6, 7, 8, 9]) 1 1,
   .step (.cmp .eq (.reg 7) (.lit 7)) 37 2,
   .step (.cmp .eq (.reg 7) (.lit 8)) 34 3,
   .step (.cmp .eq (.reg 7) (.lit 9)) 34 4,
   .step (.cmp .eq (.reg 7) (.lit 0)) 11 5,
   .step (.cmp .eq (.reg 7) (.lit 1)) 16 6,
   .step (.cmp .eq (.reg 7) (.lit 2)) 19 7,
   .step (.cmp .eq (.reg 7) (.lit 3)) 13 8,
   .step (.cmp .eq (.reg 7) (.lit 4)) 23 9,
   .step (.cmp .eq (.reg 7) (.lit 5)) 26 10,
   .step (.cmp .eq (.reg 7) (.lit 6)) 19 29,
   .step (.select .lt 3 (.reg 8) (.reg 9) (.reg 9) (.reg 8)) 12 12,
   .jump 14,
   .step (.set 3 (.lit 0)) 14 14,
   .step (.bin .add 4 (.reg 8) (.reg 9)) 15 15,
   .jump 39,
   .step (.set 3 (.lit 0)) 17 17,
   .step (.select .lt 4 (.reg 8) (.reg 9) (.reg 8) (.reg 9)) 18 18,
   .jump 39,
   .step (.bin .sub 3 (.reg 8) (.reg 9)) 20 20,
   .step (.select .lt 3 (.reg 8) (.reg 9) (.lit 0) (.reg 3)) 21 21,
   .step (.set 4 (.reg 8)) 22 22,
   .jump 39,
   .step (.set 3 (.lit 0)) 24 24,
   .step (.set 4 (.reg 8)) 25 25,
   .jump 39,
   .step (.set 3 (.lit 0)) 27 27,
   .step (.set 4 (.reg 9)) 28 28,
   .jump 39,
   .step (.set 3 (.reg 8)) 30 30,
   .step (.cmp .eq (.reg 7) (.lit 10)) 32 31,
   .step (.bin .sub 3 (.reg 8) (.lit 1)) 32 32,
   .step (.set 4 (.reg 3)) 33 33,
   .jump 39,
   .step (.set 3 (.lit 1)) 35 35,
   .step (.set 4 (.lit 1)) 36 36,
   .jump 39,
   .step (.set 3 (.lit 0)) 38 38,
   .step (.set 4 (.lit 0)) 39 39,
   .step (.pack 2 [5, 6, 7, 8, 9]) 40 40,
   .ret true]

abbrev Layout (q : CheckedProc) := Body q code 5
def args (t : Trees) (c : State) (out : Option Limits) :=
  #[Shared.loan t.a,Shared.loan t.b,some (c.value t),out.map (fun v=>Value.word v.lo.toUInt64),out.map (fun v=>Value.word v.hi.toUInt64)]
def init (t : Trees) (c : State) := ((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (some (c.value t))
def prepared (t : Trees) (c : State) :=
  let start := ((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b))
  let heads := (start.set 5 (some (c.a.value t.a))).set 6 (some (c.b.value t.b))
  ((heads.put 7 c.mode.word).set 8 (reg c.a.n)).set 9 (reg c.b.n)
abbrev ask (c : State) := bounds c.mode c.a.n c.b.n
def post (t : Trees) (c : State) (m : Memory) (out : Limits) : Post :=
  StructuralKeys.Owned.output true (args t c (some out)) m
abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (t : Trees) (m : Memory) (c : State) (i : Nat) (out : Limits) :=
  At p pol q 10 i m (prepared t c) (post t c m out)

theorem finish (g : Layout q) (s : State) (out : Limits) :
    At p pol q 10 39 m (((prepared t s).set 3 (reg out.lo)).set 4 (reg out.hi)) (post t s m out) := by
  refine Records.pack (g.site 39) (Next.fields t s) rfl ?_
  exact At.finish (g.site 40) (args t s (some out)) rfl ⟨rfl,rfl,rfl⟩

theorem largest (site : q.code[pc]? = some (.step (.select .lt i a b b a) y z))
    (low : l < UInt64.size) (high : r < UInt64.size)
    (one : readArg (packed n s) a = .ok l.toUInt64) (two : readArg (packed n s) b = .ok r.toUInt64)
    (next : At p pol q n y m (Bank.set s i (reg (max l r))) P) : At p pol q n pc m s P := by
  refine At.write site i _ ?_ next
  have cmp := Library.cmp_lt low high
  by_cases less : l < r
  · rw [Nat.max_eq_right (by omega)]
    simp [runOp,one,two,cmp,less,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · rw [Nat.max_eq_left (by omega)]
    simp [runOp,one,two,cmp,less,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

theorem lower (site : q.code[pc]? = some (.step (.select .lt i a b (.lit 0) old) y z))
    (low : l < UInt64.size) (high : r < UInt64.size)
    (one : readArg (packed n s) a = .ok l.toUInt64) (two : readArg (packed n s) b = .ok r.toUInt64)
    (diff : readArg (packed n s) old = .ok (l.toUInt64-r.toUInt64))
    (next : At p pol q n y m (Bank.set s i (reg (l-r))) P) : At p pol q n pc m s P := by
  refine At.write site i _ ?_ next
  have cmp := Library.cmp_lt low high
  by_cases less : l < r
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    have zero_ : readArg (packed n s) (.lit 0) = .ok 0 := rfl
    simp [runOp,one,two,cmp,less,zero_,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · rw [Library.word_sub (show r ≤ l by omega)] at diff
    simp [runOp,one,two,cmp,less,diff,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

end Hint

end Algebra

end ViveProofs.Libraries.BTree
