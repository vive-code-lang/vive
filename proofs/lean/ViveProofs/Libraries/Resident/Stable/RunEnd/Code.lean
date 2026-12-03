-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Comparator
import ViveProofs.Libraries.Resident.Stable.Model.NaturalRun

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

def code (cmp : String) : List Instr :=
  [.step (.set 9 (.reg 2)) 1 1,
   .step (.set 10 (.reg 3)) 2 2,
   .step (.bin .add 7 (.reg 2) (.lit 1)) 3 3,
   .step (.cmp .lt (.reg 7) (.reg 3)) 4 28,
   .step (.call cmp [] [0, 1, 9, 7, 6] []) 5 31,
   .step (.cmp .eq (.reg 6) (.lit 2)) 14 6,
   .step (.drop 6) 7 7,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 8 8,
   .step (.cmp .lt (.reg 7) (.reg 3)) 9 22,
   .step (.bin .sub 8 (.reg 7) (.lit 1)) 10 10,
   .step (.call cmp [] [0, 1, 8, 7, 6] []) 11 31,
   .step (.cmp .eq (.reg 6) (.lit 2)) 22 12,
   .step (.drop 6) 13 13,
   .jump 7,
   .step (.drop 6) 15 15,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 16 16,
   .step (.cmp .lt (.reg 7) (.reg 3)) 17 25,
   .step (.bin .sub 8 (.reg 7) (.lit 1)) 18 18,
   .step (.call cmp [] [0, 1, 8, 7, 6] []) 19 31,
   .step (.cmp .eq (.reg 6) (.lit 2)) 20 25,
   .step (.drop 6) 21 21,
   .jump 15,
   .step (.set 4 (.reg 7)) 23 23,
   .step (.set 5 (.lit 0)) 24 24,
   .ret true,
   .step (.set 4 (.reg 7)) 26 26,
   .step (.set 5 (.lit 1)) 27 27,
   .ret true,
   .step (.set 4 (.reg 3)) 29 29,
   .step (.set 5 (.lit 0)) 30 30,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  cmp : Target p
  body : Body q (code cmp.name) 5
  worker : Shared.Layout p cmp.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let cmp ← target p q 4
  let body ← body? q (code cmp.name) 5
  return ⟨cmp,body.down,← Shared.read p cmp.proc⟩

def bit (back : Bool) : UInt64 := if back then 1 else 0

abbrev Answer := Option (Nat × Bool)

def args (w : Window) (lo hi : Nat) (out : Answer) : Slots :=
  #[w.slice w.initial,w.policyRef,reg lo,reg hi,out.bind fun p => reg p.1,out.bind fun p => word (bit p.2)]

def base (w : Window) (lo hi : Nat) (s : Bank) :=
  let data := (s.set 0 (w.slice w.initial)).set 1 w.policyRef
  ((((data.set 2 (reg lo)).set 3 (reg hi)).set 4 none).set 5 none).set 6 none

def state (w : Window) (lo hi k : Nat) (s : Bank) := (base w lo hi s).set 7 (reg k)

abbrev Span (w : Window) := NaturalRun.Span w.order (w.read w.initial)
abbrev Chain (w : Window) := NaturalRun.Chain w.order (w.read w.initial)

def response (w : Window) (lo hi : Nat) : Answer → Prop
  | none => w.mayRefuse
  | some (cut,back) => Span w lo hi cut back

def result (w : Window) (lo hi : Nat) (m : Memory) : Post := fun ok fields after =>
  ∃ v, ok = v.isSome ∧ fields = args w lo hi v ∧ after = m ∧ response w lo hi v

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 11

def advance (back : Bool) := if back then 15 else 7
def finish (back : Bool) := if back then 25 else 22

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

def Goes (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (w : Window)
    (lo hi : Nat) (back : Bool) (k : Nat) := Chain w back lo (k+1) → ∀ s,
      PC p pol q (advance back) m (state w lo hi k s) (result w lo hi m)

end RunEnd

end ViveProofs.Libraries.Resident.Stable
