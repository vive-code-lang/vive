-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Series
import ViveProofs.Libraries.Resident.Stable.Splice.Worker

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace InPlace

def code (merge : String) : List Instr :=
  [.step (.set 5 (.lit 1)) 1 1,
   .step (.set 6 (.lit 0)) 2 2,
   .step (.bin .sub 7 (.reg 4) (.reg 6)) 3 3,
   .step (.cmp .lt (.reg 5) (.reg 7)) 4 11,
   .step (.bin .add 8 (.reg 6) (.reg 5)) 5 5,
   .step (.bin .sub 10 (.reg 4) (.reg 8)) 6 6,
   .step (.select .lt 11 (.reg 10) (.reg 5) (.reg 10) (.reg 5)) 7 7,
   .step (.bin .add 9 (.reg 8) (.reg 11)) 8 8,
   .step (.call merge [] [0, 1, 2, 3, 6, 8, 9] []) 9 16,
   .step (.set 6 (.reg 9)) 10 10,
   .jump 2,
   .step (.bin .sub 12 (.reg 4) (.reg 5)) 12 12,
   .step (.cmp .le (.reg 12) (.reg 5)) 13 14,
   .ret true,
   .step (.bin .add 5 (.reg 5) (.reg 5)) 15 15,
   .jump 1,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  merge : Target p
  body : Body q (code merge.name) 8
  splice : Splice.Layout p merge

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 8
  return ⟨t,(← body? q (code t.name) 8).down,← Splice.inspect p t⟩

def args (w : Window) (data : Storage) := w.childArgs data ++ #[reg w.n]

def base (w : Window) (data : Storage) (s : Bank) := (w.child data s).set 4 (reg w.n)
def pass (w : Window) (data : Storage) (width : Nat) (s : Bank) := (base w data s).set 5 (reg width)
def state (w : Window) (data : Storage) (width k : Nat) (s : Bank) := (pass w data width s).set 6 (reg k)
def atCall (w : Window) (data : Storage) (width k : Nat) (s : Bank) :=
  ((state w data width k s).set 8 (reg (k+width))).set 9 (reg (edge k (width+width) w.n))

def result (w : Window) (data : Storage) (m : Memory) : Post := fun ok fields next =>
  ∃ ys, fields = args w ys ∧ next = m ∧ Completed w data ys 0 w.n ok

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 13

abbrev RunsOf (w : Window) (data : Storage) := Series w.order (w.read data) w.n
abbrev PrefixOf (w : Window) (data : Storage) := PrefixRuns w.order (w.read data) w.n

def Start (p : Checked) (pol : RunPolicy) (q : CheckedProc) (w : Window) (m : Memory) (width : Nat) :=
  ∀ data, w.Valid data → RunsOf w data width 0 → ∀ s, PC p pol q 1 m (pass w data width s) (result w data m)

def Sweep (p : Checked) (pol : RunPolicy) (q : CheckedProc) (w : Window) (m : Memory) (width k : Nat) :=
  ∀ data, w.Valid data → RunsOf w data width k → PrefixOf w data (width+width) k →
    ∀ s, PC p pol q 2 m (state w data width k s) (result w data m)

end InPlace

end ViveProofs.Libraries.Resident.Stable
