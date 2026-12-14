-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteProbe.Code

namespace Vive.Core.Reference.Library.ByteProbe
open Machine
open WordMap (Pair)
open WordMap.KeyForm (hash)

/-- Every occupied bucket starts with a placement digest and a field
    for the matching policy. The policy can use that field as a key or
    as an ordinal. Additional fields move with the resident. -/
structure Input (K : Type) [WordMap.KeyForm K] where
  r : UTF8.Request
  table : WordMap.Table K
  key : K
  policy : Option Value
  stored : Pair K → Value
  extra : Pair K → List Value
  accepts : Pair K → Bool
  agree : ∀ y, accepts y → hash y.key=hash key
  layout : WordMap.Layout table.width
  fit : WordMap.KeyForm.home table.width key < 2^64
  valid : (MapProbe.Search.mk table.cells (WordMap.KeyForm.home table.width key) accepts).Valid

namespace Input
variable {K : Type} [WordMap.KeyForm K] (x : Input K)
def search : MapProbe.Search (Pair K) := ⟨x.table.cells,WordMap.KeyForm.home x.table.width x.key,x.accepts⟩
def record (y : Pair K) := Value.record (.word (hash y.key) :: x.stored y :: x.extra y)
def buckets := x.table.cells.map (Option.map x.record)
theorem buckets_at (i : Nat) : x.buckets[i]?.join=(x.table.at? i).map x.record := by
  rw [buckets,Array.getElem?_map,WordMap.Table.at?];cases x.table.cells[i]? <;>rfl

def storage := Value.indexed x.table.len x.buckets
def owner := Value.record [x.storage,.word (WordMap.mask x.table.width)]
def cells := some (Value.reference x.storage)
def view := Bytes.view x.r.view
def mask := word (WordMap.mask x.table.width)
def hash := word (WordMap.KeyForm.hash x.key)
def start := word x.search.origin.toUInt64
def answer := x.search.get
def bucket (y : Pair K) := Value.reference (x.record y)
def held (y : Pair K) := some (Value.reference (x.stored y))
def vote (y : Pair K) (ok : Option Value) := #[x.policy,x.view,x.held y,ok]

def args : Mode → Slots
  | .borrow => #[x.cells,x.mask,x.hash,x.policy,x.view,none,none,none]
  | .position => #[some x.owner,x.policy,x.view,x.hash,none]

def result (mode : Mode) (i : Nat) (hit : Option (Pair K)) : Slots :=
  match mode with
  | .borrow =>
    #[x.cells,x.mask,x.hash,x.policy,x.view,word i.toUInt64,word (if hit.isSome then 0 else 1),hit.map x.bucket]
  | .position => #[some x.owner,x.policy,x.view,x.hash,word i.toUInt64]

def row (mode : Mode) (i : Nat) (y : Option (Pair K)) (hash inc key test : Option Value := none) : Slots :=
  match mode with
  | .borrow => #[x.cells,x.mask,x.hash,x.policy,x.view,word i.toUInt64,word 0,y.map x.bucket,x.start,hash,key,test,inc]
  | .position => #[some x.owner,x.policy,x.view,x.hash,word i.toUInt64,x.cells,x.mask,x.start,y.map x.bucket,hash,key,test,inc]

def finishes (mode : Mode) (p : Checked) (n : Nat) (f : Frame) :=
  Returns p x.r.policy n f x.r.mem x.answer.isSome (x.result mode x.search.cursor x.answer) x.r.mem

def reaches (mode : Mode) (p : Checked) (q : CheckedProc) (n i : Nat) :=
  ∀ h k,x.finishes mode p n ⟨q,mode.pc 11,x.row mode i none h k⟩

end Input

end Vive.Core.Reference.Library.ByteProbe
