-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.ArithmeticProofs
import Vive.Core.Optimize.FmaGroups
import Vive.Core.Optimize.FiniteFma
import Vive.Core.ReadWindowBounds
import Vive.Core.Reference.Primitive

namespace Vive.Core.FmaGroups

/-- Every selected lane's real register-indexed u32le load reads the original
    four bytes and commits exactly one word to the original Reference frame. -/
theorem load_selected (g : Group p f pc) (member : (lane,i) ∈ g.lanes.zipIdx)
    (whole : g.first.offset + 32 ≤ view.length)
    (source : Reference.readByteView slots src = .ok view)
    (address : Reference.readArg slots (.reg idx) = .ok offset)
    (position : offset.toNat = lane.offset) :
    Reference.runOp policy slots mem (.byteLoad dst src (.reg idx) .u32le) =
      .ok ⟨true, slots.set! dst (some (.word (view.wordAt mem offset.toNat .u32le))), mem⟩ := by
  have fits : offset.toNat + ByteLayout.u32le.bytes ≤ view.length := by
    simpa [ByteLayout.bytes,position] using g.lane_fits member whole
  simp [Reference.runOp,source,address, Nat.not_lt_of_ge fits, bind, Except.bind, pure, Except.pure]

private abbrev Bits := IEEE.Raw .binary32
private abbrev Registers := Nat → Bits

private def update (regs : Registers) (index : Nat) (bits : Bits) : Registers :=
  fun i => if i = index then bits else regs i

private def fused (x y : Nat → Bits) (regs : Registers) (l : Lane) : Bits :=
  IEEE.fma .binary32 (x l.offset) (y l.offset) (regs l.acc)

private def sequential (x y : Nat → Bits) (regs : Registers) : List Lane → Registers
  | [] => regs
  | l :: ls => sequential x y (update regs l.acc (fused x y regs l)) ls

private def scatter (x y : Nat → Bits) (incoming regs : Registers) : List Lane → Registers
  | [] => regs
  | l :: ls => scatter x y incoming (update regs l.acc (fused x y incoming l)) ls

private theorem independent (x y : Nat → Bits) (incoming regs : Registers) (lanes : List Lane)
    (agree : ∀ l ∈ lanes, regs l.acc = incoming l.acc)
    (distinct : (lanes.map (·.acc)).Nodup) :
    sequential x y regs lanes = scatter x y incoming regs lanes := by
  induction lanes generalizing regs with
  | nil => rfl
  | cons l ls ih =>
    have unique := List.nodup_cons.mp distinct
    have first : fused x y regs l = fused x y incoming l := by
      simp [fused,agree l (by simp)]
    simp only [sequential, scatter, first]
    apply ih _ _ unique.2
    intro other member
    have different : other.acc ≠ l.acc := by
      intro equal
      exact unique.1 (List.mem_map.mpr ⟨other,member,equal⟩)
    simp [update,different,agree other (List.mem_cons_of_mem l member)]

/-- Reading the eight original accumulators together and scattering the
    results has the same register image as the eight source-ordered FMAs. -/
theorem Group.gather_scatter (g : Group p f pc) (x y : Nat → Bits) (regs : Registers) :
    sequential x y regs g.lanes = scatter x y regs regs g.lanes :=
  independent x y regs regs g.lanes (fun _ _ => rfl) g.distinct

/-- A scalar history obtains the same sticky status as combining all lane
    flags at once, for every flag and every incoming thread status. -/
theorem sticky (raised : List Bool) (initial : Bool) :
    raised.foldl (· || ·) initial = (initial || raised.any id) := by
  induction raised generalizing initial with
  | nil => simp
  | cons bit rest ih =>
    simp [List.foldl, List.any, ih, Bool.or_assoc]

end Vive.Core.FmaGroups

namespace Vive.Core.FiniteFma
open Reference

def viewBits (view : ByteView) (mem : Memory) (offset : Nat) : IEEE.Raw .binary32 :=
  BitVec.ofNat 32 (view.wordAt mem offset .u32le).toNat

/-- The preflight examines every complete, aligned word relative to the
    original descriptor, including interior descriptors with an unaligned base. -/
def FiniteWords (view : ByteView) (mem : Memory) : Prop :=
  ∀ offset, offset % 4 = 0 → offset + 4 ≤ view.length →
    (IEEE.decode .binary32 (viewBits view mem offset)).isFinite = true

theorem finite_iff_exponent (v : IEEE.Raw .binary32) :
    (IEEE.decode .binary32 v).isFinite = true ↔ v.toNat / 8388608 % 256 ≠ 255 := by
  unfold IEEE.decode
  change IEEE.Number.isFinite (if v.toNat / 8388608 % 256 == 255 then _ else _) = true ↔ _
  by_cases special : v.toNat / 8388608 % 256 = 255
  · simp only [special, beq_self_eq_true, ↓reduceIte]
    split <;> simp [IEEE.Number.isFinite]
  · simp only [beq_eq_false_iff_ne.mpr special, Bool.false_eq_true, ↓reduceIte]
    split <;> simp [IEEE.Number.isFinite, special]

/-- The original u32le read on a projected 32-byte group sees the exact word
    certified in the retained caller view. The native address need not be aligned. -/
theorem selected_lane_finite (v : ByteView) (m : Memory) (finite : FiniteWords v m)
    {start groups block lane : Nat} (aligned : start % 4 = 0)
    (starts : start ≤ v.length) (covered : groups ≤ (v.length-start)/32)
    (member : block < groups) (within : lane < 8) :
    (IEEE.decode .binary32 (viewBits
      {v with start := v.start + (start + 32*block), length := 32} m (4*lane))).isFinite = true := by
  have original := finite (start + 32*block + 4*lane) (by omega)
    (lane_in_view starts covered member within)
  have rebased := ReadWindows.window_layout v m (start + 32*block) (4*lane) .u32le
  unfold viewBits at original ⊢
  rw [show ({v with start := v.start + (start+32*block), length := 32} : ByteView).wordAt m (4*lane) .u32le =
    v.wordAt m (start+32*block+4*lane) .u32le from rebased]
  exact original

end Vive.Core.FiniteFma

#print axioms Vive.Core.FmaGroups.load_selected
#print axioms Vive.Core.FmaGroups.sticky

#print axioms Vive.Core.FmaGroups.Group.gather_scatter
#print axioms Vive.Core.FiniteFma.lane_in_view
#print axioms Vive.Core.FiniteFma.finite_iff_exponent
#print axioms Vive.Core.FiniteFma.selected_lane_finite
#print axioms Vive.IEEE.fma32_nonNaN
#print axioms Vive.IEEE.fma32_unique
#print axioms Vive.IEEE.finite_fma_fold32
