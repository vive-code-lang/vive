-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Probe.Code

namespace Vive.Core.Reference.Library.PackedKey.Probe
open Machine
abbrev Pair := WordMap.Pair Key
structure Input where
  r : Query
  table : OwnerMap.Table Key
  valid : OwnerMap.Table.Valid table
  sized : ∀ y∈table.entries, y.key.sized
  read : Pair → Value

namespace Input
variable (x : Input)
def owner := x.table.owner x.read
def cells := some (Value.reference (x.table.storage x.read))
def view := Bytes.view x.r.view
def mask := word (WordMap.mask x.table.width)
def key := x.r.key
def hash := word (ContentKey.digest x.key)
def search := OwnerMap.Table.search x.table x.key
def start := word x.search.origin.toUInt64
def answer := x.search.get
def work := OwnerMap.Table.work x.table x.key
def bucket (y : Pair) := Value.reference (y.record x.read)
def held (_x : Input) (y : Pair) := some (ContentKey.view y.key)
def vote (y : Pair) (ok : Option Value) := #[Policy.loan,x.view,x.held y,ok]

def args : Mode → Slots
  | .borrow => #[x.cells,x.mask,x.hash,Policy.loan,x.view,none,none,none]
  | .position => #[some x.owner,Policy.loan,x.view,x.hash,none]

def result (mode : Mode) (i : Nat) (hit : Option Pair) : Slots :=
  match mode with
  | .borrow =>
    #[x.cells,x.mask,x.hash,Policy.loan,x.view,word i.toUInt64,word (if hit.isSome then 0 else 1),hit.map x.bucket]
  | .position => #[some x.owner,Policy.loan,x.view,x.hash,word i.toUInt64]

def row (mode : Mode) (i : Nat) (y : Option Pair) (hash inc key test : Option Value := none) : Slots :=
  match mode with
  | .borrow => #[x.cells,x.mask,x.hash,Policy.loan,x.view,word i.toUInt64,word 0,y.map x.bucket,x.start,hash,key,test,inc]
  | .position => #[some x.owner,Policy.loan,x.view,x.hash,word i.toUInt64,x.cells,x.mask,x.start,y.map x.bucket,hash,key,test,inc]

def finishes (mode : Mode) (p : Checked) (n : Nat) (f : Frame) :=
  Returns p x.r.policy n f x.r.mem x.answer.isSome (x.result mode x.search.cursor x.answer) x.r.mem

def reaches (mode : Mode) (p : Checked) (q : CheckedProc) (n i : Nat) :=
  ∀ h k,x.finishes mode p n ⟨q,mode.pc 11,x.row mode i none h k⟩

theorem size (h : x.table.at? i=some y) : y.key.sized := x.sized y ((x.table.member y).mpr ⟨i,h⟩)
theorem cost : x.r.group ≤ ContentKey.units x.key := x.r.complete_words
theorem fits : x.r.group ≤ x.work := by
  have n := x.cost
  dsimp only [work,OwnerMap.Table.work];omega
theorem live (y : Pair) : x.answer=some y ↔ y∈x.table.entries ∧ ContentKey.same y.key x.key :=
  OwnerMap.Table.hits x.valid
end Input

end Vive.Core.Reference.Library.PackedKey.Probe
