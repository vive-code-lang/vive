-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Core.IR.ByteLayout

namespace Vive.Core.BitDemand

/-- Every physical read lives inside the logical access whose success or refusal
    Core observes. Both backends take the checked extent from this record. -/
structure Footprint where
  logical : ByteLayout
  layout : ByteLayout
  offset : Nat
  shift : Nat
  within : offset + layout.bytes ≤ logical.bytes
  deriving Repr, DecidableEq

def Footprint.full (logical : ByteLayout) : Footprint :=
  ⟨logical,logical,0,0,by simp⟩

instance : Inhabited Footprint := ⟨.full .u8⟩

theorem Footprint.fits (f : Footprint) {index extent : Nat} (admitted : index + f.logical.bytes ≤ extent) :
    index + f.offset + f.layout.bytes ≤ extent := by
  have := f.within
  omega

structure Plan where
  decisions : Std.HashMap Nat Bool := {}
  windows : Std.HashMap Nat Footprint := {}
  deriving Inhabited

def Plan.read (p : Plan) (pc : Nat) (logical : ByteLayout) : Footprint :=
  match p.windows[pc]? with
  | some f => if f.logical = logical then f else .full logical
  | none => .full logical

theorem Plan.read_logical (p : Plan) (pc : Nat) (logical : ByteLayout) :
    (p.read pc logical).logical = logical := by
  unfold read
  split
  · split <;> first | assumption | rfl
  · rfl

theorem Plan.read_within (p : Plan) (pc : Nat) (logical : ByteLayout) :
    (p.read pc logical).offset + (p.read pc logical).layout.bytes ≤ logical.bytes := by
  simpa only [read_logical] using (p.read pc logical).within

end Vive.Core.BitDemand
