-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Actions
import Vive.Core.Native.ObjectC.Members

namespace Vive.Core.Native.ObjectC
open C.Objects Reference Reference.ObjectCodec
open Interleaving.Objects (MemberByte)

private def product (s : ObjectShape) := s matches .product ..

private def elements (s : ObjectShape) (pos : Position) : Copies :=
  (block s).template (fun a => [a.width]) 0 pos

private theorem elements_run {s : ObjectShape} {pos : Position} (rooted : pos.depth = 0) :
    (elements s pos).run [] = (schedule s (pos.eval [])).map fun a => (a.offset,a.atom.width) := by
  have step := (block s).expansion (fun a => [a.width]) [] pos (by simp [rooted])
  simp only [List.length_nil] at step
  rw [elements, step]
  unfold schedule
  induction (block s).accesses (pos.eval []) <;> simp [events, *]

/-- Copy complete array fields or visit their scalar elements according to
    the parsed loop positions. Neither script observes temporary padding. -/
def fieldLoads (s : ObjectShape) (pos : Position := .root) (selected : Std.HashSet Nat := {}) : Copies :=
  if product s then
    Script.many (parts s).attach fun child => fieldLoads child.val.1 (.member pos child.val.2) selected
  else if !selected.isEmpty && selected.contains (pos.eval []) then elements s pos
  else .step pos s.layout.size .done
termination_by sizeOf s
decreasing_by exact smaller child.property

theorem fieldLoads_fit (ok : aligned s) (rooted : pos.depth = 0) (hit : (k,w) ∈ (fieldLoads s pos selected).run []) :
    pos.eval [] ≤ k ∧ k+w ≤ pos.eval [] + s.layout.size := by
  rw [fieldLoads.eq_def s pos selected] at hit
  split at hit
  · rw [Script.run_many,List.mem_flatMap] at hit
    obtain ⟨⟨⟨child,off⟩,part⟩,_,hit⟩ := hit
    have bounds := fieldLoads_fit (pos := .member pos off) (aligned_part ok part) rooted hit
    have room := ((geometry ok).2.part part).2
    simp only [Position.eval] at bounds
    omega
  · split at hit
    · rw [elements_run rooted,List.mem_map] at hit
      obtain ⟨a,mem,eq⟩ := hit
      cases eq
      exact footprint ok mem
    · simp [Script.run] at hit
      omega
termination_by sizeOf s
decreasing_by exact smaller part

theorem fieldLoads_cover (ok : aligned s) (pos : Position) (rooted : pos.depth = 0) (hit : MemberByte i s (pos.eval [])) :
    ∃ k w, (k,w) ∈ (fieldLoads s pos selected).run [] ∧ k ≤ i ∧ i < k+w := by
  rw [fieldLoads.eq_def s pos selected]
  split
  · have agg : composite s := by cases s <;> simp_all [product, composite]
    obtain ⟨child,off,part,hit⟩ := member_part hit agg
    obtain ⟨k,w,has,range⟩ := fieldLoads_cover (selected := selected) (aligned_part ok part) (.member pos off) rooted hit
    refine ⟨k,w,?_,range⟩
    rw [Script.run_many,List.mem_flatMap]
    exact ⟨⟨(child,off),part⟩,by simp,has⟩
  · split
    · rw [elements_run rooted]
      obtain ⟨a,mem,lo,hi⟩ := (coverage (base := 0) (off := pos.eval []) (pos := i) ok).mpr (by simpa using hit)
      exact ⟨a.offset,a.atom.width,List.mem_map.mpr ⟨a,mem,rfl⟩, by omega, by omega⟩
    · exact ⟨_,_,List.mem_cons_self, hit.inside⟩
termination_by sizeOf s
decreasing_by exact smaller part

theorem fieldLoads_byte {s : ObjectShape} {src dst : ByteArray}
    (ok : aligned s) (input : from_+s.layout.size ≤ src.size) (output : to_+s.layout.size ≤ dst.size)
    (hit : MemberByte i s 0) : ((fieldLoads s .root selected).apply src dst from_ to_).data[to_+i]? = src.data[from_+i]? := by
  let access := fun (x : Nat × Nat) => Access.mk {(default : Atom) with width := x.2} x.1
  let steps := ((fieldLoads s .root selected).run []).map access
  have eq : (fieldLoads s .root selected).apply src dst from_ to_ = transfers steps src dst from_ to_ := by
    unfold Copies.apply transfers steps
    rw [List.foldl_map]
  rw [eq]
  have range := hit.inside
  apply transfers_in _ (by omega) (by omega)
  obtain ⟨k,w,mem,lo,hi⟩ := fieldLoads_cover (selected := selected) ok .root rfl hit
  exact ⟨access (k,w), List.mem_map.mpr ⟨(k,w),mem,rfl⟩, by dsimp [access]; omega,
    by dsimp [access]; omega⟩

end Vive.Core.Native.ObjectC
