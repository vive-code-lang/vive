-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Table
import ViveProofs.Libraries.Resident.Stable.Model.Remaining
import ViveProofs.Libraries.Resident.Swap

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Apply

/-- A slice passes its base and length before the plan and exchanges
    through a checked worker. A whole vector swaps its own slots. -/
def code (exchange : Option String) : List Instr :=
  let plan := if exchange.isSome then 3 else 1
  let n := plan+1
  let first := plan+2
  let pos := plan+3
  let source := plan+4
  let move := match exchange with
    | some name => .call name [] [0,1,2,pos,source] []
    | none => .swap 0 (.reg pos) (.reg source)
  [.step (.set first (.lit 0)) 1 1,
   .step (.cmp .lt (.reg first) (.reg n)) 2 13,
   .step (.set pos (.reg first)) 3 3,
   .step (.load source plan (.reg first)) 4 14,
   .step (.cmp .eq (.reg source) (.reg first)) 11 5,
   .step move 6 14,
   .step (.store plan (.reg pos) (.reg pos)) 7 14,
   .step (.set pos (.reg source)) 8 8,
   .step (.load source plan (.reg source)) 9 14,
   .step (.cmp .eq (.reg source) (.reg first)) 10 5,
   .step (.store plan (.reg pos) (.reg pos)) 11 14,
   .step (.bin .add first (.reg first) (.lit 1)) 12 12,
   .jump 1,.ret true,.ret false]

abbrev SwapWorker (p : Checked) := Worker p (fun r => PLift (Body r Exchange.code 2))

structure Certificate (p : Checked) (q : CheckedProc) where
  exchange : SwapWorker p
  body : Body q (code (some exchange.name)) 3

def inspect (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let exchange ← Worker.find? p q 5 fun r => body? r Exchange.code 2
  return ⟨exchange,(← body? q (code (some exchange.name)) 3).down⟩

def args (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (bounded := true) : Slots :=
  if bounded then #[w.root data,word w.first,reg w.n,some (.owner id_ xs),reg w.n]
  else #[w.root data,some (.owner id_ xs),reg w.n]

def regs (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (first : Nat) (cur last : Option Value)
    (bounded := true) : Slots :=
  (((args w data id_ xs bounded).push (reg first)).push cur).push last

def scan (q : CheckedProc) (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (first : Nat)
    (cur last : Option Value) (bounded := true) : Machine.Frame := ⟨q,1,regs w data id_ xs first cur last bounded⟩

/-- On a new cycle, the old source register is immaterial. Each
    exchange leaves the next index in both cursor registers. -/
def follow (q : CheckedProc) (w : Window) (data : Storage) (id_ : Nat) (xs : Table) (first i : Nat)
    (last : Option Value) (bounded := true) : Machine.Frame :=
  if i = first then ⟨q,3,regs w data id_ xs first (reg i) last bounded⟩
  else ⟨q,8,regs w data id_ xs first (reg i) (reg i) bounded⟩

/-- The bound counts actual Reference steps, including the worker of a nested call. -/
def Reach (p : Checked) (pol : RunPolicy) (m : Memory) (a b : Machine.Frame) (cost : Nat) :=
  ∀ {out fuel}, Returns p pol fuel b m true out m → Returns p pol (fuel+cost) a m true out m

end Apply

end ViveProofs.Libraries.Resident.Stable
