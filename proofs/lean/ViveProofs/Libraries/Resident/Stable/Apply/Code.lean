-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Table
import ViveProofs.Libraries.Resident.Stable.Model.Remaining
import ViveProofs.Libraries.Resident.Swap

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

def code (exchange : String) : List Instr :=
  [.step (.set 8 (.reg 4)) 1 1,
   .step (.set 5 (.lit 0)) 2 2,
   .step (.cmp .lt (.reg 5) (.reg 4)) 3 13,
   .step (.set 6 (.reg 5)) 4 4,
   .step (.load 7 3 (.reg 6)) 5 14,
   .step (.cmp .eq (.reg 7) (.reg 5)) 10 6,
   .step (.call exchange [] [0, 1, 2, 6, 7] []) 7 14,
   .step (.store 3 (.reg 6) (.reg 6)) 8 14,
   .step (.set 6 (.reg 7)) 9 9,
   .jump 4,
   .step (.store 3 (.reg 6) (.reg 6)) 11 14,
   .step (.bin .add 5 (.reg 5) (.lit 1)) 12 12,
   .jump 2,
   .ret true,
   .ret false]

structure Certificate (p : Checked) (q : CheckedProc) where
  exchange : Worker p (fun r => PLift (Body r Exchange.code 2))
  body : Body q (code exchange.name) 4

def inspect (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let exchange ← Worker.find? p q 6 fun r => body? r Exchange.code 2
  return ⟨exchange,(← body? q (code exchange.name) 4).down⟩

def args (w : Window) (data : Storage) (id_ : Nat) (xs : Table) : Slots :=
  #[w.root data,word w.first,reg w.n,some (.owner id_ xs),reg w.n]

def regs (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (first : Nat) (cur last : Option Value) : Slots :=
  #[w.root data,word w.first,reg w.n,some (.owner id_ xs),reg w.n,reg first,cur,last,reg w.n]

def scan (q : CheckedProc) (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (first : Nat)
    (cur last : Option Value) : Machine.Frame := ⟨q,2,regs w data id_ xs first cur last⟩

def follow (q : CheckedProc) (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (first i : Nat)
    (last : Option Value) : Machine.Frame := ⟨q,4,regs w data id_ xs first (reg i) last⟩

/-- The bound counts actual Reference steps, including the worker of a nested call. -/
def Reach (p : Checked) (pol : RunPolicy) (m : Memory) (a b : Machine.Frame) (cost : Nat) :=
  ∀ {out fuel}, Returns p pol fuel b m true out m → Returns p pol (fuel+cost) a m true out m

end Apply

end ViveProofs.Libraries.Resident.Stable
