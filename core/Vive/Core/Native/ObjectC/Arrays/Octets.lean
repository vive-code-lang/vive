-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Arrays.Effects
import Vive.Core.Native.ViewC.Packed

namespace Vive.Core.Native.ObjectC.Arrays
open Reference
open Machine (Match Segment)
open Locals (Frozen free)
open C.Objects.Arrays (Action)
variable {p : C.Objects.Machine.Loan} {xs : Subarray Value} {l : ByteLayout}

private theorem byte (image : Segment (.scalar .octet) p xs) (inside : i < xs.size)
    (got : xs.array[xs.start+i]? = some (.octet x)) : p.captured[p.off+i]! = x := by
  obtain ⟨_,at_,h⟩ := image.members i (by rw [image.length]; exact inside)
  rw [address xs inside,got] at at_
  cases at_
  cases h with
  | scalar value data =>
    cases value.1
    have one : (ObjectShape.scalar .octet).layout.size = 1 := by rw [ObjectShape.layout.eq_def]; rfl
    have exact_ := (ObjectCodec.fetch_iff.mp (data 0 (by rw [one]; decide))).2
    simpa [one,ObjectCodec.lane] using exact_

private def lane (xs : Subarray Value) (i : Nat) (l : ByteLayout) (j : Nat) (acc : UInt64) :
    Result (ForInStep UInt64) :=
  match xs.array[xs.start+i+j]? with
  | some (.octet b) => .ok (.yield (acc ||| (b.toUInt64 <<< (l.shiftAt j).toUInt64)))
  | _ => .error "reference: expected an initialized octet"

private theorem collect (image : Segment (.scalar .octet) p xs) (ks : List Nat)
    (inside : ∀ j ∈ ks, i+j < xs.size) (run : forIn ks acc (lane xs i l) = .ok value) :
    ks.foldl (fun w j => w ||| (p.captured[p.off+i+j]!.toUInt64 <<< (l.shiftAt j).toUInt64)) acc = value := by
  induction ks generalizing acc with
  | nil => cases run; rfl
  | cons j js ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,head,tail⟩ := Result.bind_ok run
    unfold lane at head
    split at head <;> try contradiction
    rename_i b hit
    cases head
    rw [List.foldl_cons,Nat.add_assoc p.off,byte image (inside j (.head _)) (by simpa [Nat.add_assoc] using hit)]
    exact ih (fun k h => inside k (.tail _ h)) tail

/-- A successful slice read saw each initialized octet at the same byte
    position in the live C array. Only the selected span needs to fit. -/
private theorem observed (image : Segment (.scalar .octet) p xs) (inside : i+l.bytes ≤ xs.size)
    (run : forIn ([:l.bytes] : Std.Range) 0 (lane xs i l) = .ok value) :
    C.Objects.Arrays.readOctets C.Views.Packed.portable l p i = value := by
  rw [Std.Range.forIn_eq_forIn_range'] at run
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,←List.range_eq_range'] at run
  have none_ : C.Views.Packed.portable.select (C.ByteIO.layout l).alternative = none := by
    cases (C.ByteIO.layout l).alternative <;> rfl
  rw [C.Objects.Arrays.readOctets,C.ByteIO.Program.read,none_]
  rw [C.ByteIO.assemble,C.ByteIO.layout,C.ByteIO.lanes,List.foldl_map]
  apply collect image _ _ run
  intro j hj
  have := List.mem_range.mp hj
  omega

private theorem outside {count : Nat} (i : UInt64) (bound : count < 2^64) :
    C.Objects.Arrays.short l count.toUInt64 i = decide (count < i.toNat + l.bytes) := by
  have n : count.toUInt64.toNat = count := Nat.mod_eq_of_lt bound
  unfold C.Objects.Arrays.short
  split
  · subst l
    simp only [UInt64.le_iff_toNat_le,n,ByteLayout.bytes,decide_eq_decide]
    omega
  · have w : l.bytes.toUInt64.toNat = l.bytes := Nat.mod_eq_of_lt (by cases l <;> decide)
    rw [ViewC.Packed.distance,n,w]

theorem octets (st : Match ctx base m s c) (pins_ : Frozen passed need ctx c outer pins)
    (access : (ctx.kind e.source.slot).points → need e.source.slot) (shape : Matches reg ctx e (.scalar .octet))
    (write : free pins (some dst)) (dst_ : ctx.address dst = some d) (arg : ctx.words.arg idx = some x)
    (ran : runOp policy s m (.octetLoad dst e.source.slot idx l) = .ok out) :
    Follows passed need ctx base m c outer pins (.octetLoad dst e.source.slot idx l) (.octets d e x l y n) out y n := by
  obtain ⟨v,live,rest⟩ := Result.bind_ok ran
  obtain ⟨p,cells,source,read,_,image⟩ := resolve st pins_ access shape live
  cases source <;> try contradiction
  obtain ⟨i,got,tail⟩ := Result.bind_ok rest
  have pos := Machine.Eval.word (base := base) (st.arg got arg)
  have short := outside (l := l) i image.bound.1
  rw [image.length] at short
  dsimp only at tail
  by_cases miss : cells.size < i.toNat + l.bytes
  · have h : cells.stop - cells.start < i.toNat + l.bytes := miss
    rw [if_pos h] at tail
    cases tail
    refine ⟨_,rfl,?_,st,pins_,Locals.silent rfl,.same⟩
    simp only [Action.eval,pos,read,bind,Option.some_bind,image.length,short]
    simp [miss]
  have h : ¬cells.stop - cells.start < i.toNat + l.bytes := miss
  rw [if_neg h] at tail
  simp only [pure_bind] at tail
  obtain ⟨w,run,done⟩ := Result.bind_ok tail
  cases done
  have value := observed image (Nat.le_of_not_gt miss) run
  have held := pins_.update (Machine.Change.set (v := .number w) trivial) write (fun _ a => a) (Locals.silent rfl)
  refine ⟨_,rfl,?_,st.assigned dst_ w,held,Locals.silent rfl,.first⟩
  simp only [Action.eval,pos,read,bind,Option.some_bind,image.length,short]
  simp [miss,value,st.put dst_ w]

end Vive.Core.Native.ObjectC.Arrays
