-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Octets.Data

/-! A packed field reads consecutive initialized octets from the
    named subrange. The complete width must fit before any lane
    contributes its byte to the result. -/
namespace Vive.Core.Reference.Library.Collection

namespace Octets

def gather (f : Nat → UInt8) (l : ByteLayout) := (List.range l.bytes).foldl
  (fun acc k => acc ||| ((f k).toUInt64 <<< (l.shiftAt k).toUInt64)) 0
def field (s : Subarray Value) (i : Nat) (l : ByteLayout) := gather (fun k => at_ s (i+k)) l
@[simp] theorem single (s : Subarray Value) (i : Nat) : field s i .u8 = (at_ s i).toUInt64 := by
  change ((0 : UInt64) ||| ((at_ s (i+0)).toUInt64 <<< 0)) = _
  simp
def area (s : Subarray Value) (start size : Nat) := Value.slice s.array (s.start+start) (s.start+start+size)
theorem whole (s : Subarray Value) : area s 0 s.size=Value.slice s.array s.start s.stop := by
  unfold area Subarray.size; rw [Nat.add_zero,Nat.add_sub_of_le s.start_le_stop]
private def lane (xs : Array Value) (start : Nat) (l : ByteLayout) (i : Nat) (acc : UInt64) : Result (ForInStep UInt64) := do
  let some (.octet b) := xs[start+i]? | throw "reference: expected an initialized octet"
  return .yield (acc ||| (b.toUInt64 <<< (l.shiftAt i).toUInt64))
private theorem collects (xs : Array Value) (start : Nat) (l : ByteLayout) (f : Nat → UInt8)
    (ks : List Nat) (h : ∀ k∈ks,xs[start+k]?=some (.octet (f k))) (acc : UInt64) :
    forIn ks acc (lane xs start l) =
      .ok (ks.foldl (fun v k => v ||| ((f k).toUInt64 <<< (l.shiftAt k).toUInt64)) acc) := by
  induction ks generalizing acc with
  | nil => rfl
  | cons k ks ih =>
    have read := h k (by simp)
    have rest := ih (fun j e => h j (by simp [e]))
    rw [List.forIn_cons]
    simp only [lane,read,pure,Except.pure,bind,Except.bind,List.foldl_cons]
    exact rest _

theorem packed (v : Valid s) (range : start+n≤s.size)
    (seen : liveAt slots src=.ok (area s start n)) (read : readArg slots pos=.ok i) :
    runOp pol slots mem (.octetLoad dst src pos l)=
      if i.toNat+l.bytes≤n then .ok ⟨true,slots.set! dst (word (field s (start+i.toNat) l)),mem⟩ else .ok ⟨false,slots,mem⟩ := by
  simp only [runOp,seen,area,read,bind,Except.bind,pure,Except.pure,Nat.add_sub_cancel_left]
  by_cases h : i.toNat+l.bytes≤n
  · rw [if_pos h,if_neg (Nat.not_lt.mpr h),Std.Range.forIn_eq_forIn_range']
    have ok : (forIn (List.range l.bytes) 0 (lane s.array (s.start+start+i.toNat) l))=
        .ok (field s (start+i.toNat) l) := by
      apply collects
      intro k e
      have hk := List.mem_range.mp e
      have initial := v.read (i:=start+i.toNat+k) (by omega)
      simpa [Nat.add_assoc] using initial
    simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,←List.range_eq_range']
    change (forIn (List.range l.bytes) 0 (lane _ _ _) >>= _) = _
    rw [ok]; rfl
  · rw [if_neg h,if_pos (Nat.lt_of_not_ge h)]
end Octets

end Vive.Core.Reference.Library.Collection
