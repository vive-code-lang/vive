-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Comparator
import ViveProofs.Libraries.Resident.Stable.Model.NaturalRun

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

def bit (back : Bool) : UInt64 := if back then 1 else 0

def code (cmp tail : String) : List Instr :=
  [.step (.set 10 (.lit 1)) 1 1,
   .step (.set 11 (.lit 0)) 2 2,
   .step (.bin .add 6 (.reg 2) (.lit 1)) 3 3,
   .step (.cmp .le (.reg 3) (.reg 6)) 4 7,
   .step (.set 4 (.reg 3)) 5 5,
   .step (.set 5 (.lit 0)) 6 6,
   .ret true,
   .step (.call cmp [] [0,1,2,6,7] []) 8 17,
   .step (.cmp .eq (.reg 7) (.lit 2)) 9 13,
   .step (.call tail [] [10,8,0,3,6,1] []) 10 17,
   .step (.set 4 (.reg 8)) 11 11,
   .step (.set 5 (.lit 1)) 12 12,
   .ret true,
   .step (.call tail [] [11,9,0,3,6,1] []) 14 17,
   .step (.set 4 (.reg 9)) 15 15,
   .step (.set 5 (.lit 0)) 16 16,
   .ret true,
   .ret false]

/-- Both callers lend the same endpoints and view. The scan returns
    the endpoint, and the caller publishes its chosen direction. -/
def scanCode (cmp : String) : List Instr :=
  [.step (.set 6 (.reg 4)) 1 1,
   .step (.bin .add 7 (.reg 6) (.lit 1)) 2 2,
   .step (.cmp .lt (.reg 7) (.reg 3)) 3 10,
   .step (.bin .add 8 (.reg 6) (.lit 1)) 4 4,
   .step (.clear 9) 5 5,
   .step (.call cmp [] [2,5,6,8,9] []) 6 12,
   .step (.select .eq 10 (.reg 9) (.lit 2) (.lit 1) (.lit 0)) 7 7,
   .step (.cmp .eq (.reg 10) (.reg 0)) 8 10,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 9 9,
   .jump 1,
   .step (.bin .add 1 (.reg 6) (.lit 1)) 11 11,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  cmp : Target p
  tail : Target p
  body : Body q (code cmp.name tail.name) 6
  scan : Body tail.proc (scanCode cmp.name) 5
  worker : Shared.Layout p cmp.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let cmp ← target p q 7
  let tail ← target p q 9
  let body ← body? q (code cmp.name tail.name) 6
  let scan ← body? tail.proc (scanCode cmp.name) 5
  return ⟨cmp,tail,body.down,scan.down,← Shared.read p cmp.proc⟩

abbrev Answer := Option (Nat × Bool)

def args (w : Window) (lo hi : Nat) (out : Answer) : Slots :=
  #[w.slice w.initial,w.policyRef,reg lo,reg hi,out.bind fun p => reg p.1,out.bind fun p => word (bit p.2)]

def tailArgs (w : Window) (lo hi : Nat) (back : Bool) (cut : Option Nat) : Slots :=
  #[word (bit back),cut.bind reg,w.slice w.initial,reg hi,reg (lo+1),w.policyRef]

def initial (w : Window) (lo hi : Nat) (back : Bool) (s : Bank) :=
  let input := (s.put 0 (bit back)).set 1 none
  (((input.set 2 (w.slice w.initial)).set 3 (reg hi)).set 4 (reg (lo+1))).set 5 w.policyRef

def cursor (w : Window) (lo hi : Nat) (back : Bool) (k : Nat) (s : Bank) :=
  (initial w lo hi back s).set 6 (reg k)

abbrev Span (w : Window) := NaturalRun.Span w.order (w.read w.initial)
abbrev Chain (w : Window) := NaturalRun.Chain w.order (w.read w.initial)

def response (w : Window) (lo hi : Nat) : Answer → Prop
  | none => w.mayRefuse
  | some (cut,back) => Span w lo hi cut back

def result (w : Window) (lo hi : Nat) (m : Memory) : Post := fun ok fields after =>
  ∃ v, ok = v.isSome ∧ fields = args w lo hi v ∧ after = m ∧ response w lo hi v

def scanned (w : Window) (lo hi : Nat) (back : Bool) (m : Memory) : Post := fun ok fields after =>
  ∃ cut, ok = cut.isSome ∧ fields = tailArgs w lo hi back cut ∧ after = m ∧
    response w lo hi (cut.map fun i => (i,back))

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
