-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Assembly

/-! PC attribution for the placement pass. At a chosen output PC,
    identify the unique containing source span, including its input
    operation and row. Initial transfers refer to the declaration. -/
namespace ViveProofs.Diagnostics.Sites.Fields
open Vive.Core Check.PlaceOperands

theorem parameter (plan d) :
    ∃ ops : List Op, entry plan d = ops.map (transfer (slotNames d) d.location) := by
  unfold entry
  split
  · exact ⟨[],rfl⟩
  · exact (initial _ _ _).2

theorem section_ (plan scope d code pc) :
    ∃ pre post, steps plan scope d code pc = parts (slotNames d) code[pc]! d.body[pc]! pre post := by
  unfold steps
  split
  · exact ⟨[],[],rfl⟩
  · apply partition

inductive Origin (plan : Plan) (scope : ProcedureScope) (d : Proc) (code : Array Instr)
    (index : Nat) (item : Row) : Prop where
  | parameter (op : Op) (seen : (entry plan d)[index]? = some item)
      (written : item = transfer (slotNames d) d.location op)
  | instruction (pc : Nat) (ins : Instr) (original : Line) (atOp : code[pc]? = some ins) (line : d.body[pc]? = some original)
      (address : At (entry plan d) (steps plan scope d code) pc index item)
      (written : item = pair ins original ∨ ∃ op, item = transfer (slotNames d) original.location op)

theorem atIndex {i : Nat} (aligned : code.size = d.body.size)
    (found : (view (lower plan scope d code).2 (lower plan scope d code).1.body)[i]? = some item) :
    Origin plan scope d code i item := by
  rw [(placed aligned plan scope).2] at found
  rcases source found with first|⟨pc,valid,hit⟩
  · obtain ⟨ops,time⟩ := parameter plan d
    have mem := List.mem_of_getElem? first
    rw [time] at mem
    obtain ⟨op,_,same⟩ := List.mem_map.mp mem
    exact .parameter op first same.symm
  have row : pc < d.body.size := aligned ▸ valid
  refine .instruction pc _ _ (getElem?_pos code pc valid) (getElem?_pos d.body pc row) hit ?_
  obtain ⟨pre,post,part⟩ := section_ plan scope d code pc
  have seen := List.mem_of_getElem? hit.2
  rw [part,getElem!_pos code pc valid,getElem!_pos d.body pc row] at seen
  simp only [parts,List.mem_append,List.mem_singleton,List.mem_map] at seen
  rcases seen with (⟨op,_,rfl⟩|rfl)|⟨op,_,rfl⟩
  · exact .inr ⟨op,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨op,rfl⟩

/-- Each original instruction and full source row appears together
    in its own span, including when its destinations are relocated. -/
theorem retained {pc : Nat} (aligned : code.size = d.body.size)
    (old : code[pc]? = some op) (row : d.body[pc]? = some r) :
    ∃ i, At (entry plan d) (steps plan scope d code) pc i (pair op r) ∧
      (view (lower plan scope d code).2 (lower plan scope d code).1.body)[i]? = some (pair op r) := by
  obtain ⟨valid,rfl⟩ := Array.getElem?_eq_some_iff.mp old
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp row
  obtain ⟨pre,post,part⟩ := section_ plan scope d code pc
  rw [getElem!_pos code pc valid,getElem!_pos d.body pc inside] at part
  let base := offset (entry plan d) (steps plan scope d code) pc
  have at_ : At (entry plan d) (steps plan scope d code) pc (base+pre.length) (pair code[pc] d.body[pc]) := by
    refine ⟨Nat.le_add_right base pre.length,?_⟩
    change (steps plan scope d code pc)[base + pre.length - base]? = _
    rw [show base + pre.length - base = pre.length by omega,part]
    simp [parts]
  rw [(placed aligned plan scope).2]
  exact ⟨_,at_,at_.output valid⟩

end ViveProofs.Diagnostics.Sites.Fields
