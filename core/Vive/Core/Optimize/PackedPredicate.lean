-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PackedPredicate.Range
import Vive.Core.Optimize.PackedPredicate.Stride
import Vive.Core.Optimize.Loops.WordPath

namespace Vive.Core.PackedPredicate

structure Plan extends Address where
  valid : toAddress.Valid
  limit : Arg
  stable : step toAddress.changes limit = some 0
  view : Nat
  mask : UInt64
  test : ByteScan.Test UInt64
  found : Nat
  short : Nat
  finish : Nat

-- At least a cache line of input keeps narrow-field reductions in a vector
-- loop on host compilers that scalarize very short fixed loops.
def Plan.lanes (p : Plan) := 64 / p.bytes

private def bumps (p : CheckedProc) (head cursor pc : Nat) : Bool := Id.run do
  let some bump := Loops.followJumps? p pc | return false
  let some next := ByteScan.bump? p cursor bump | return false
  return Loops.followJumps? p next == some head

private def takeTest? (p : CheckedProc) (head cursor finish : Nat) (limit : Arg)
    (setup : List Calculation) (view field : Nat) (offset : Arg) (layout : ByteLayout)
    (next short : Nat) : Option Plan := do
  guard (layout matches .u16le | .u32le)
  let pc ← Loops.followJumps? p next
  -- A plain equality scan already has competing copy and search plans.
  let .step (.bin .band masked (.reg slot) (.lit mask)) next _ ← p.code[pc]? | none
  guard (slot == field)
  let (t,yes,no) ← ByteScan.testAt? p (← Loops.followJumps? p next) masked
  let .lit bound := t.bound | none
  let onTrue := bumps p head cursor no
  guard (onTrue != bumps p head cursor yes)
  let address : Address := ⟨cursor, setup, offset, layout.bytes, field, masked⟩
  if fixed : step address.changes limit = some 0 then
    let ⟨valid⟩ ← address.check?
    return ⟨address,valid,limit,fixed,view,mask,⟨t.cmp,bound,t.byteOnLeft,onTrue⟩,
      if onTrue then yes else no,short,finish⟩
  else none

/-- Count consecutive little-endian fields until a comparison exits. Only
    source-word calculations and a single checked read precede the test. -/
def plan? (p : CheckedProc) (head : Nat) : Option Plan := do
  let .step (.cmp .lt (.reg i) limit) start finish ← p.code[head]? | none
  let mut setup := #[]
  let mut pc := start
  for _ in [:p.code.size] do
    match p.code[pc]! with
    | .jump j => pc := j
    | .step (.bin op dst l r) next _ =>
      guard (op matches .add | .mul)
      setup := setup.push {dst, op, left := l, right := r}
      pc := next
    | .step (.byteLoad field view offset layout) next short =>
      return ← takeTest? p head i finish limit setup.toList view field offset layout next short
    | _ => none
  none

/-- On every completed prefix the trip limit retains its entry value. -/
theorem Plan.limit_kept (p : Plan) (s : Frame) (vs : List UInt64) :
    input (p.toAddress.passed s p.mask vs) p.limit = input s p.limit := by
  simpa using (p.toAddress.passed_related p.valid (s := s) (mask := p.mask) (vs := vs)).input p.stable

private theorem toNat_plus (base : UInt64) (n : Nat) (room : base.toNat + n < UInt64.size) :
    (base + n.toUInt64).toNat = base.toNat + n := by
  have eq : base + n.toUInt64 = (base.toNat + n).toUInt64 := by
    simp [UInt64.ofNat_add]
  rw [eq]
  exact UInt64.toNat_ofNat_of_lt room

/-- From the first wrapped offset through the last complete field and the
    next probe, clipping bounds both word additions by their extents. -/
theorem Address.clipped (a : Address) (ok : a.Valid) (s : Frame) (len limit : UInt64)
    (room : (a.origin s).toNat ≤ len.toNat) (start : (s a.cursor).toNat ≤ limit.toNat)
    (fits : vs.length ≤ available (a.origin s).toNat len.toNat a.bytes (limit.toNat - (s a.cursor).toNat)) :
    (a.passed s mask vs a.cursor).toNat = (s a.cursor).toNat + vs.length ∧
    (a.origin (a.passed s mask vs)).toNat = (a.origin s).toNat + vs.length * a.bytes := by
  have index := Nat.le_trans fits (Nat.min_le_left _ _)
  have last := Nat.le_trans fits (Nat.min_le_right _ _)
  have off := Nat.le_trans (Nat.mul_le_mul_right a.bytes last) (Nat.div_mul_le_self _ _)
  constructor
  · rw [a.passed_cursor ok]
    apply toNat_plus
    have := limit.toNat_lt_size
    omega
  · rw [a.passed_origin ok, UInt64.mul_comm, ← UInt64.ofNat_mul]
    apply toNat_plus
    have := len.toNat_lt_size
    omega
end Vive.Core.PackedPredicate
