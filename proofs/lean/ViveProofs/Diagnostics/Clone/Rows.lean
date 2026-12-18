-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Clone.Stream

/-! Locate a row in the original reachable stream by its final PC,
    or retrieve the complete generated segment at a source PC. -/
namespace ViveProofs.Diagnostics.Clone
open Vive.Core KeyLower

variable {src : Array Line} {emit : Emit}

theorem Blocks.names (b : Blocks leaves src bs emit stream locals start final labels rows) :
    labels.map Prod.fst = stream.map (fun p => blockName p.2) := by
  induction b <;> simp_all

/-- An output row and its precise position inside the segment reified
    from a source instruction. The associated label points to the
    first line of this segment in the final instruction array. -/
def Origin (leaves : Thunk (Std.HashSet String)) (src : Array Line) (bs : List (String × Ty)) (emit : Emit) (stream : List (Instr × Nat)) (labels : List (String × Nat))
    (index : Nat) (row : Line) (op : Instr) (pc : Nat) :=
  ∃ before after base locals code extra,
    stream = before ++ (op,pc)::after ∧ (blockName pc,base) ∈ labels ∧ base ≤ index ∧
    emit locals src[pc]! op after = .ok (code,extra) ∧
      (segment leaves bs src[pc]! code extra)[index - base]? = some row

theorem Origin.position (at_ : Origin leaves src bs emit stream labels idx line op pc) :
    (op,pc) ∈ stream ∧ line.location = src[pc]!.location := by
  obtain ⟨_,_,_,_,_,_,rfl,_,_,_,seen⟩ := at_
  exact ⟨by simp,inherits (List.mem_of_getElem? seen)⟩

theorem Blocks.locate {index : Nat} (chain : Blocks leaves src bs emit stream locals start final labels rows)
    (found : rows[index]? = some line) : ∃ op pc, Origin leaves src bs emit stream labels (start+index) line op pc := by
  induction chain generalizing index with
  | nil => simp at found
  | @cons locals pc ins rest code extra start final labels rows made later ih =>
    let batch := segment leaves bs src[pc]! code extra
    change (batch ++ rows)[index]? = some line at found
    by_cases inside : index < batch.length
    · rw [List.getElem?_append_left inside] at found
      exact ⟨ins,pc,[],rest,start,locals,code,extra,rfl,by simp,by omega,made,by rwa [show start + index - start = index by omega]⟩
    rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at found
    obtain ⟨op,pc',before,after,base,acc,items,extra',seq,mark,bound,call,row⟩ := ih found
    have same : start + (segment leaves bs src[pc]! code extra).length + (index - batch.length) = start + index := by
      change start + batch.length + (index - batch.length) = _
      omega
    rw [same] at bound row
    exact ⟨op,pc',(ins,pc)::before,after,base,acc,items,extra',by simp [seq],by simp [mark],bound,call,row⟩

/-- In the other direction, the numeric label of any reachable PC
    points to its complete segment of instructions in the new body. -/
theorem Blocks.slice (chain : Blocks leaves src bs emit stream locals start final labels rows) (member : (op,pc) ∈ stream) :
    ∃ before after prior rest acc items extra, stream = prior ++ (op,pc)::rest ∧
      emit acc src[pc]! op rest = .ok (items,extra) ∧
      rows = before ++ segment leaves bs src[pc]! items extra ++ after ∧
      (blockName pc,start+before.length) ∈ labels := by
  induction chain with
  | nil => contradiction
  | @cons locals site ins tail code extra start final labels rows made later ih =>
    rcases List.mem_cons.mp member with same|more
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact ⟨[],rows,[],tail,locals,code,extra,rfl,made,rfl,by simp⟩
    obtain ⟨pre,post,prior,rest,acc,items,snap,stream_,seen,seq,lab⟩ := ih more
    refine ⟨segment leaves bs src[site]! code extra ++ pre,post,(ins,site)::prior,rest,acc,items,snap,
      by simp [stream_],seen,by simp [seq],?_⟩
    simp only [List.length_append,← Nat.add_assoc]
    exact List.mem_cons_of_mem _ lab

end ViveProofs.Diagnostics.Clone
