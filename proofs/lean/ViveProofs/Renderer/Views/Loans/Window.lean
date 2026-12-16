-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Projection
import ViveProofs.Renderer.Product.Header

/-! A local byte window uses the same descriptor projection as a
    call argument. It can only grant writes inside the parent's range. -/
namespace ViveProofs.Renderer.Views.Loans
open Vive Vive.Core Reference Native
open C.Views (Vars Block)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots}

private theorem rights (get : C.Views.readView c j = some parent)
    (allowed : ViewC.Group.editable vars i → ViewC.Group.editable vars j)
    (sub : Group.Within (contains d) (contains parent)) :
    Effects vars c (c.set! i (some (.view d))) m m := by
  refine ⟨.refl,?_⟩
  rintro r n ⟨k,u,ty,held,hit⟩
  by_cases eq : i=k
  · subst k
    have inside : i < c.size := by simpa using (Array.getElem?_eq_some_iff.mp held).1
    simp [inside] at held
    subst u
    refine ⟨j,parent,allowed ty,?_,sub _ _ hit⟩
    unfold C.Views.readView at get
    split at get <;> cases get
    assumption
  · exact ⟨k,u,ty,by simpa [eq] using held,hit⟩

theorem whole (h : Storage vars.length m s c homes)
    (ok : ViewC.Group.descriptorLoan vars dst src b) (full : b.bounds? = none)
    (read : readByteView s src = .ok v) :
    Follows (.window b (C.label y) label) vars m c y n ⟨true,s.set! dst (some (.byteView v)),m⟩ homes := by
  obtain ⟨write,kind,which,allowed⟩ := ok
  obtain ⟨d,seen,enc,backed⟩ := h.view read
  obtain ⟨_,slot,_⟩ := Option.map_eq_some.mp kind
  refine ⟨_,?_,h.updated (List.getElem?_eq_some_iff.mp slot).1 (.view enc backed),rights seen allowed (fun _ _ hit => hit)⟩
  simp [Block.eval,C.Views.Call.ByteWindow.child?,C.Views.getView,full,which,seen,write]

open ByteRanges.RowWindows

private theorem cutOffset (h : Storage vars.length m s c homes) [Named homes vars]
    {b : C.Views.Call.Cut} (start : ViewC.reads vars first b.origin)
    (grid : ViewC.Group.seriesLoan vars series b.series?)
    (ran : readWindowStart s first extent k series = .ok off) :
    b.offset? (C.Views.lookup vars c) extent k =
      some (off.filter fun i => i.toNat + k.toNat ≤ extent.toNat) := by
  obtain ⟨i,read,ran⟩ := Result.bind_ok ran
  have base := integer (h.arg read start)
  cases series <;> cases bs : b.series? <;> simp [ViewC.Group.seriesLoan,bs] at grid
  · cases ran
    by_cases big : k > extent
    · have := UInt64.lt_iff_toNat_lt.mp big
      have outside : ¬i.toNat+k.toNat≤extent.toNat := by omega
      simp [C.Views.Call.Cut.offset?,bs,big,Option.filter,outside]
    · have room : i > extent - k ↔ ¬i.toNat+k.toNat≤extent.toNat := by
        have small : k.toNat ≤ extent.toNat := by simpa [UInt64.lt_iff_toNat_lt] using big
        rw [gt_iff_lt,UInt64.lt_iff_toNat_lt,UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr small)]
        omega
      by_cases fits : i.toNat+k.toNat≤extent.toNat <;>
        simp [C.Views.Call.Cut.offset?,bs,big,base,room,Option.filter,fits]
  · obtain ⟨p,pitch,ran⟩ := Result.bind_ok ran
    obtain ⟨r,rows,ran⟩ := Result.bind_ok ran
    obtain ⟨j,index,ran⟩ := Result.bind_ok ran
    cases ran
    simp only [C.Views.Call.Cut.offset?,bs,base,integer (h.arg pitch grid.1),
      integer (h.arg rows grid.2.1),integer (h.arg index grid.2.2),bind,Option.bind,pure]
    cases hit : offset? extent i k p r j with
    | none => rfl
    | some atByte => simp [Option.filter,offset_within hit]

theorem openWindow (h : Storage vars.length m s c homes) [Named homes vars]
    (rule : ViewC.Group.windowLoan vars w b) (ran : runOp policy s m (.openWindow w) = .ok out) :
    Follows (.window b (C.label y) (C.label n)) vars m c y n out homes := by
  obtain ⟨⟨write,kind,which,allowed⟩,picked⟩ := rule
  cases bounds : b.bounds? <;> simp only [bounds,Option.any_none,Option.any_some,Bool.false_eq_true] at picked
  obtain ⟨start,count,grid⟩ := of_decide_eq_true picked
  obtain ⟨v,base,more⟩ := Result.bind_ok ran
  obtain ⟨k,len,more⟩ := Result.bind_ok more
  obtain ⟨off,loc,more⟩ := Result.bind_ok more
  obtain ⟨d,get,_,enc,live⟩ := h.binding base which
  have size := integer (h.arg len count)
  have offset := cutOffset h start grid loc
  have extent : v.length.toUInt64 = d.len := by simp [← enc.length]
  rw [extent,enc.length] at offset
  cases off with
  | none =>
    cases more
    exact ⟨c,by simp [Block.eval,C.Views.Call.ByteWindow.child?,bounds,get,size,offset],h,.refl⟩
  | some i =>
    by_cases inside : i.toNat+k.toNat≤v.length
    · obtain ⟨child,made,holds,sub⟩ := Group.projected_view enc live inside
      have taken : v.window i.toNat k.toNat = some (Group.projected v i k) := by
        simp [ByteView.window,Group.projected,Nat.not_lt.mpr inside]
      simp only [Option.bind,taken,pure,Except.pure,Except.ok.injEq] at more
      cases more
      obtain ⟨_,slot,_⟩ := Option.map_eq_some.mp kind
      have bound := (List.getElem?_eq_some_iff.mp slot).1
      have seen : C.Views.readView c w.source = some d := by simpa [C.Views.getView,which] using get
      refine ⟨_,?_,h.updated bound holds,rights seen allowed sub⟩
      simp [Block.eval,C.Views.Call.ByteWindow.child?,bounds,get,size,offset,Option.filter,inside,made,write]
    · have rejected : v.window i.toNat k.toNat = none := by simp [ByteView.window,Nat.lt_of_not_ge inside]
      simp only [Option.bind,rejected,pure,Except.pure,Except.ok.injEq] at more
      cases more
      refine ⟨c,?_,h,.refl⟩
      simp [Block.eval,C.Views.Call.ByteWindow.child?,bounds,get,size,offset,Option.filter,inside]

namespace Rows

/-- Match the complete footprint test, including the parameter order. -/
def helper (header : String) := C.Read.function header "bool" "vv_rt_byte_windows_fit"
  "uint64_t len, uint64_t first, uint64_t width, uint64_t pitch, uint64_t rows"
  (C.Read.skip "if (!width || !rows) return true;
    if (width > len || first > len - width) return false;
    const bool back = pitch >> 63;
    const uint64_t room = back ? first : len - width - first;
    const vv_product_words travel = vv_word_product(rows - 1, back ? -pitch : pitch);
    return !travel.hi && travel.lo <= room;")

def run (wide : Bool) (header : String) (len first width pitch rows : UInt64) : Option Bool := do
  helper header
  if width = 0 ∨ rows = 0 then return true
  unless width ≤ len ∧ first ≤ len-width do return false
  let step := if pitch >>> 63 = 0 then pitch else -pitch
  let room := if pitch >>> 63 = 0 then len-width-first else first
  let (hi,lo) ← (C.Scalar.Header.Product.read wide header).bind (·.apply (rows-1) step)
  return decide (hi.val.toNat.toUInt64 = 0 ∧ lo.val.toNat.toUInt64 ≤ room)

theorem linked {wide : Bool} (exact_ : helper header = some ()) (mul : C.Scalar.Header.Product.Accepted wide header)
    (len first width pitch rows : UInt64) :
    run wide header len first width pitch rows = some (decide (Fits len first width pitch rows)) := by
  unfold run
  simp only [exact_,bind,Option.bind_some]
  simp only [← guard_agrees,Product.verified mul,Product.expected,Product.small,Product.upper]
  by_cases empty : width = 0 ∨ rows = 0
  · rcases empty with h|h <;> simp [h]
  simp only [not_or] at empty
  by_cases hi : width ≤ len
  · by_cases lo : first ≤ len-width <;> simp [hi,lo,empty.1,empty.2,-UInt64.toNat_mul]
  · simp [hi,empty.1,empty.2]
end Rows

end ViveProofs.Renderer.Views.Loans
