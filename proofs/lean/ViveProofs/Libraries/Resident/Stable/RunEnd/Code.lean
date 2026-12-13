-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Comparator
import ViveProofs.Libraries.Resident.Stable.Model.NaturalRun

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunEnd

def bit (back : Bool) : UInt64 := if back then 1 else 0
def start (back : Bool) := if back then 16 else 6

/-- Both directions scan adjacent keys. The stop test and returned flag
    distinguish a strict descent from a nondecreasing run. -/
def scanCode (cmp : String) (back : Bool) : List Instr :=
  let a := start back
  let stop := a+7
  [.step (.drop 6) (a+1) (a+1),
   .step (.bin .add 7 (.reg 7) (.lit 1)) (a+2) (a+2),
   .step (.cmp .le (.reg 3) (.reg 7)) (a+3) (a+4),
   .jump stop,
   .step (.bin .sub 8 (.reg 7) (.lit 1)) (a+5) (a+5),
   .step (.call cmp [] [0,1,8,7,6] []) (a+6) 29,
   .step (.cmp .eq (.reg 6) (.lit 2)) (if back then a else stop) (if back then stop else a),
   .step (.set 4 (.reg 7)) (a+8) (a+8),
   .step (.set 5 (.lit (bit back))) (a+9) (a+9),
   .ret true]

def code (cmp : String) : List Instr :=
  [.step (.set 9 (.reg 2)) 1 1,
   .step (.set 10 (.reg 3)) 2 2,
   .step (.bin .add 7 (.reg 2) (.lit 1)) 3 3,
   .step (.cmp .lt (.reg 7) (.reg 3)) 4 26,
   .step (.call cmp [] [0,1,9,7,6] []) 5 29,
   .step (.cmp .eq (.reg 6) (.lit 2)) (start true) (start false)] ++
  scanCode cmp false ++ scanCode cmp true ++
  [.step (.set 4 (.reg 3)) 27 27,
   .step (.set 5 (.lit 0)) 28 28,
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
      PC p pol q (start back+1) m (state w lo hi k s) (result w lo hi m)

end RunEnd

end ViveProofs.Libraries.Resident.Stable
