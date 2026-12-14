-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Comparator
import ViveProofs.Libraries.Resident.Stable.Model.NaturalRun

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

def bit (back : Bool) : UInt64 := if back then 1 else 0

def code (cmp tail : String) : List Instr :=
  [.step (.set 8 (.lit 1)) 1 1,
   .step (.set 9 (.lit 0)) 2 2,
   .step (.bin .add 6 (.reg 2) (.lit 1)) 3 3,
   .step (.cmp .le (.reg 3) (.reg 6)) 4 7,
   .step (.set 4 (.reg 3)) 5 5,
   .step (.set 5 (.lit 0)) 6 6,
   .ret true,
   .step (.call cmp [] [0,1,2,6,7] []) 8 13,
   .step (.cmp .eq (.reg 7) (.lit 2)) 9 11,
   .step (.call tail [] [8,4,5,0,3,6,1] []) 10 13,
   .ret true,
   .step (.call tail [] [9,4,5,0,3,6,1] []) 12 13,
   .ret true,
   .ret false]

/-- The two callers lend the same endpoints and view. The direction
    is fixed throughout the one scan of adjacent residents. -/
def scanCode (cmp : String) : List Instr :=
  [.step (.set 7 (.reg 5)) 1 1,
   .step (.bin .add 8 (.reg 7) (.lit 1)) 2 2,
   .step (.cmp .lt (.reg 8) (.reg 4)) 3 10,
   .step (.bin .add 9 (.reg 7) (.lit 1)) 4 4,
   .step (.clear 10) 5 5,
   .step (.call cmp [] [3,6,7,9,10] []) 6 14,
   .step (.select .eq 11 (.reg 10) (.lit 2) (.lit 1) (.lit 0)) 7 7,
   .step (.cmp .eq (.reg 11) (.reg 0)) 8 10,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 9 9,
   .jump 1,
   .step (.bin .add 12 (.reg 7) (.lit 1)) 11 11,
   .step (.set 1 (.reg 12)) 12 12,
   .step (.set 2 (.reg 0)) 13 13,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  cmp : Target p
  tail : Target p
  body : Body q (code cmp.name tail.name) 4
  scan : Body tail.proc (scanCode cmp.name) 6
  worker : Shared.Layout p cmp.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let cmp ← target p q 7
  let tail ← target p q 9
  let body ← body? q (code cmp.name tail.name) 4
  let scan ← body? tail.proc (scanCode cmp.name) 6
  return ⟨cmp,tail,body.down,scan.down,← Shared.read p cmp.proc⟩

abbrev Answer := Option (Nat × Bool)

def args (w : Window) (lo hi : Nat) (out : Answer) : Slots :=
  #[w.slice w.initial,w.policyRef,reg lo,reg hi,out.bind fun p => reg p.1,out.bind fun p => word (bit p.2)]

def tailArgs (w : Window) (lo hi : Nat) (back : Bool) (out : Answer) : Slots :=
  #[word (bit back),out.bind fun p => reg p.1,out.bind fun p => word (bit p.2),
    w.slice w.initial,reg hi,reg (lo+1),w.policyRef]

def initial (w : Window) (lo hi : Nat) (back : Bool) (s : Bank) :=
  let outputs := ((s.put 0 (bit back)).set 1 none).set 2 none
  (((outputs.set 3 (w.slice w.initial)).set 4 (reg hi)).set 5 (reg (lo+1))).set 6 w.policyRef

def cursor (w : Window) (lo hi : Nat) (back : Bool) (k : Nat) (s : Bank) :=
  (initial w lo hi back s).set 7 (reg k)

abbrev Span (w : Window) := NaturalRun.Span w.order (w.read w.initial)
abbrev Chain (w : Window) := NaturalRun.Chain w.order (w.read w.initial)

def response (w : Window) (lo hi : Nat) : Answer → Prop
  | none => w.mayRefuse
  | some (cut,back) => Span w lo hi cut back

def result (w : Window) (lo hi : Nat) (m : Memory) (frame : Answer → Slots) : Post := fun ok fields after =>
  ∃ v, ok = v.isSome ∧ fields = frame v ∧ after = m ∧ response w lo hi v

def follows (back : Bool) (r : UInt64) := if back then r = 2 else r ≠ 2

theorem match_iff (rank : Rank ord x y r) : follows back r ↔ NaturalRun.before ord back x y := by
  cases back with
  | false => exact rank.left
  | true =>
    refine ⟨fun eq => ⟨rank.right.mp ?_,fun f => (rank.left.mpr f) eq⟩,?_⟩
    · change r = 2 at eq; rw [eq]; decide
    · intro h
      by_cases diff : r = 2
      · exact diff
      · exact (h.2 (rank.left.mp diff)).elim

end RunEnd

end ViveProofs.Libraries.Resident.Stable
