-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Model
import Vive.Core.Reference.Library.Collection.Dense.Append.Model

/-! A splice holds two buffers. The removed interval is unread in
    a drain. Either the other buffer already holds the result, or
    it holds a donor waiting to be installed at the cut. -/
namespace Vive.Core.Reference.Library.VectorSplice
open Collection.Dense (Buffer box owned)
open VectorInto (Cursor Input Query)

structure Window where
  removed : Cursor
  other : Buffer
  cut : UInt64
  install : UInt64

def Window.wrap (w : Window) (cap : Nat) :=
  Value.record [VectorDrain.drain cap w.removed,box w.other,.word w.cut,.word w.install]

abbrev Request := Input Window

def pair (cap : Nat) (w : Window) (item : Option Value := none) : Slots :=
  #[some (w.wrap cap),item]

def observe (k : Query) (r : Request) : Adapter.Call :=
  let w := r.value
  match k with
  | .length =>
    let view := some (Value.reference (w.wrap r.cap))
    ⟨#[view,none],r.mem,r.policy,0,true,#[view,word w.removed.pending.size.toUInt64],r.mem⟩
  | .pop back =>
    let (rest,item) := VectorInto.visit back w.removed
    ⟨pair r.cap w,r.mem,r.policy,0,item.isSome,pair r.cap {w with removed:=rest} item,r.mem⟩

/-- When installation is pending the original vector already has room.
    If installation is complete, the drain has no outside residents. -/
structure Ready (cap : Nat) (w : Window) : Prop where
  other : Collection.Dense.Valid w.other
  installed : w.install = 0 → w.removed.kept = #[]
  pending : w.install ≠ 0 → w.cut.toNat ≤ w.removed.kept.size ∧
    w.removed.kept.size + w.other.len ≤ cap ∧ cap ≤ Collection.Dense.limit

def Window.size (w : Window) := w.removed.kept.size + w.other.len

def Window.result (w : Window) (cap : Nat) : Buffer :=
  let outside := w.removed.kept.toList
  let cut := w.cut.toNat
  if w.install = 0 then w.other
  else ⟨cap,(outside.take cut ++ w.other.items.toList ++ outside.drop cut).toArray⟩

def Window.free (w : Window) (cap : Nat) (m : Memory) :=
  {m with held:=m.held - (if w.install = 0 then cap else w.other.cap)}

abbrev Closing := {r : Request // Ready r.cap r.value}
abbrev Finishing := {r : Request // Ready r.cap r.value ∧ r.value.removed.pending.size < UInt64.size}

def output (cap : Nat) (w : Window) : Slots := #[none,owned (w.result cap)]

def finish (x : Finishing) : Adapter.Call :=
  let r := x.val
  let w := r.value
  let input := pair r.cap w
  let done := w.removed.pending.size == 0
  ⟨input,r.mem,r.policy,w.size,done,if done then output r.cap w else input,
    if done then w.free r.cap r.mem else r.mem⟩

def close (x : Closing) : Adapter.Call :=
  let r := x.val
  let w := r.value
  let unread := w.removed.unread
  ⟨pair r.cap w,r.mem,r.policy,w.size+unread.length,true,output r.cap w,
    w.free r.cap (VectorDrain.discard r.mem unread)⟩

end Vive.Core.Reference.Library.VectorSplice
