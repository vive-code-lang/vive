-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Actions
import Vive.Core.Native.ObjectC.Members

namespace Vive.Core.Native.ObjectC
open C.Objects Reference Reference.ObjectCodec
open Interleaving.Objects (MemberByte)

private def product (s : ObjectShape) := s matches .product ..

/-- Each load either copies a subtree at its declared size or descends
    through its fields. Bytes in the temporary's padding are unobserved. -/
def fieldLoads (s : ObjectShape) (pos : Position := .root) : Copies :=
  if product s then
    Script.many (parts s).attach fun child => fieldLoads child.val.1 (.member pos child.val.2)
  else .step pos s.layout.size .done
termination_by sizeOf s
decreasing_by exact smaller child.property

theorem fieldLoads_fit (ok : aligned s) (hit : (k,w) ∈ (fieldLoads s pos).run []) :
    pos.eval [] ≤ k ∧ k+w ≤ pos.eval [] + s.layout.size := by
  rw [fieldLoads.eq_def s pos] at hit
  split at hit
  · rw [Script.run_many,List.mem_flatMap] at hit
    obtain ⟨⟨⟨child,off⟩,part⟩,_,hit⟩ := hit
    have bounds := fieldLoads_fit (aligned_part ok part) hit
    have room := ((geometry ok).2.part part).2
    simp only [Position.eval] at bounds
    omega
  · simp [Script.run] at hit
    omega
termination_by sizeOf s
decreasing_by exact smaller part

theorem fieldLoads_cover (pos : Position) (hit : MemberByte i s (pos.eval [])) :
    ∃ k w, (k,w) ∈ (fieldLoads s pos).run [] ∧ k ≤ i ∧ i < k+w := by
  rw [fieldLoads.eq_def s pos]
  split
  · have agg : composite s := by cases s <;> simp_all [product, composite]
    obtain ⟨child,off,part,hit⟩ := member_part hit agg
    obtain ⟨k,w,has,range⟩ := fieldLoads_cover (.member pos off) hit
    refine ⟨k,w,?_,range⟩
    rw [Script.run_many,List.mem_flatMap]
    exact ⟨⟨(child,off),part⟩,by simp,has⟩
  · exact ⟨_,_,List.mem_cons_self, hit.inside⟩
termination_by sizeOf s
decreasing_by exact smaller part

theorem fieldLoads_byte {s : ObjectShape} {src dst : ByteArray}
    (input : from_+s.layout.size ≤ src.size) (output : to_+s.layout.size ≤ dst.size)
    (hit : MemberByte i s 0) : ((fieldLoads s).apply src dst from_ to_).data[to_+i]? = src.data[from_+i]? := by
  let access := fun (x : Nat × Nat) => Access.mk {(default : Atom) with width := x.2} x.1
  let steps := ((fieldLoads s).run []).map access
  have eq : (fieldLoads s).apply src dst from_ to_ = transfers steps src dst from_ to_ := by
    unfold Copies.apply transfers steps
    rw [List.foldl_map]
  rw [eq]
  have range := hit.inside
  apply transfers_in _ (by omega) (by omega)
  obtain ⟨k,w,mem,lo,hi⟩ := fieldLoads_cover .root hit
  exact ⟨access (k,w), List.mem_map.mpr ⟨(k,w),mem,rfl⟩, by dsimp [access]; omega,
    by dsimp [access]; omega⟩

end Vive.Core.Native.ObjectC
