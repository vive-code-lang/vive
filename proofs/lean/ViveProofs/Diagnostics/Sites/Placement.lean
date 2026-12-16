-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Assembly

/-! PC attribution for the placement pass. At a chosen output PC,
    identify the unique containing source span, including its input
    operation and row. Initial transfers refer to the declaration. -/
namespace ViveProofs.Diagnostics.Sites.Fields
open Vive.Core Check.PlaceOperands

theorem parameter (plan d) :
    ∃ ops : List Op, entry plan d = ops.map (transfer (slotNames d) d.location) ∧ Batch plan ops := by
  unfold entry
  split
  · exact ⟨[],rfl,by simp [Batch]⟩
  · exact (initial _ _ _).2

/-- The source row with its physical release order after field placement. -/
def placedLine (plan : Plan) (d : Proc) (ins : Instr) (line : Line) : Line :=
  {line with priorities := if plan.products.isEmpty then line.priorities
    else (orderedLine plan (slotNames d) ins line (fields? := d.priorityFields?)).priorities}

theorem section_ (plan scope d code pc) :
    ∃ pre post, steps plan scope d code pc = parts (slotNames d) code[pc]! (placedLine plan d code[pc]! d.body[pc]!) pre post ∧ Batch plan pre ∧ Batch plan post := by
  by_cases skip : plan.products.isEmpty
  · simp only [steps,placedLine,skip,if_true]
    exact ⟨[],[],rfl,by simp [Batch],by simp [Batch]⟩
  · have row : placedLine plan d code[pc]! d.body[pc]! =
        orderedLine plan (slotNames d) code[pc]! d.body[pc]! (fields? := d.priorityFields?) := by
      have replace (line : Line) (active : Bool) (priorities) :
          let ordered := if active then {line with priorities} else line
          {line with priorities := ordered.priorities} = ordered := by
        cases active <;> rfl
      rw [placedLine,if_neg skip]
      exact replace _ _ _
    rw [steps,if_neg skip,row]
    apply partition

inductive Origin (plan : Plan) (scope : ProcedureScope) (d : Proc) (code : Array Instr)
    (index : Nat) (item : Row) : Prop where
  | parameter (op : Op) (seen : (entry plan d)[index]? = some item)
      (written : item = transfer (slotNames d) d.location op)
  | instruction (pc : Nat) (ins : Instr) (original : Line) (atOp : code[pc]? = some ins) (line : d.body[pc]? = some original)
      (address : At (entry plan d) (steps plan scope d code) pc index item)
      (written : item = pair ins (placedLine plan d ins original) ∨ ∃ op, item = transfer (slotNames d) original.location op)

private theorem entry_plan {i : Nat} (first : (entry plan d)[i]? = some item) :
    ∃ op, Planned plan op ∧ item = transfer (slotNames d) d.location op := by
  obtain ⟨ops,time,all⟩ := parameter plan d
  have mem := List.mem_of_getElem? first
  rw [time] at mem
  obtain ⟨op,where_,same⟩ := List.mem_map.mp mem
  exact ⟨op,all op where_,same.symm⟩

private theorem step_plan {d : Proc} {code : Array Instr} {line : Line} {pc i : Nat} (opAt : code[pc]? = some ins) (lineAt : d.body[pc]? = some line)
    (hit : At (entry plan d) (steps plan scope d code) pc i item) :
    item = pair ins (placedLine plan d ins line) ∨ ∃ op, Planned plan op ∧ item = transfer (slotNames d) line.location op := by
  obtain ⟨valid,rfl⟩ := Array.getElem?_eq_some_iff.mp opAt
  obtain ⟨row,rfl⟩ := Array.getElem?_eq_some_iff.mp lineAt
  obtain ⟨pre,post,part,left,right⟩ := section_ plan scope d code pc
  have seen := List.mem_of_getElem? hit.2
  rw [part,getElem!_pos code pc valid,getElem!_pos d.body pc row] at seen
  simp only [parts,List.mem_append,List.mem_singleton,List.mem_map] at seen
  rcases seen with (⟨op,mem,rfl⟩|rfl)|⟨op,mem,rfl⟩
  · exact .inr ⟨op,left op mem,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨op,right op mem,rfl⟩

theorem Origin.operation {i y n : Nat} (where_ : Origin plan scope d code i (pair (.step op y n) row)) :
    Planned plan op ∨ ∃ (pc yes no : Nat), code[pc]? = some (.step op yes no) := by
  cases where_ with
  | parameter _ seen _ =>
    obtain ⟨_,planned,eq⟩ := entry_plan seen
    cases (IR.Instruction.step.inj (congrArg Prod.fst eq)).1
    exact .inl planned
  | instruction pc ins line opAt lineAt hit _ =>
    obtain old | ⟨_,planned,eq⟩ := step_plan opAt lineAt hit
    · have issued := congrArg Prod.fst old
      cases ins <;> try contradiction
      cases (IR.Instruction.step.inj issued).1
      exact .inr ⟨pc,_,_,opAt⟩
    cases (IR.Instruction.step.inj (congrArg Prod.fst eq)).1
    exact .inl planned

theorem atIndex {i : Nat} (aligned : code.size = d.body.size)
    (found : (view (lower plan scope d code).2 (lower plan scope d code).1.body)[i]? = some item) :
    Origin plan scope d code i item := by
  rw [(placed aligned plan scope).2] at found
  rcases source found with first|⟨pc,valid,hit⟩
  · obtain ⟨op,_,same⟩ := entry_plan first
    exact .parameter op first same
  have row : pc < d.body.size := aligned ▸ valid
  refine .instruction pc _ _ (getElem?_pos code pc valid) (getElem?_pos d.body pc row) hit ?_
  obtain old | ⟨op,_,eq⟩ := step_plan (getElem?_pos code pc valid) (getElem?_pos d.body pc row) hit
  · exact .inl old
  · exact .inr ⟨op,eq⟩

/-- Each instruction appears with its source row and expanded priorities
    in its own span, including when its destinations are relocated. -/
theorem retained {pc : Nat} (aligned : code.size = d.body.size)
    (old : code[pc]? = some op) (row : d.body[pc]? = some r) :
    ∃ i, At (entry plan d) (steps plan scope d code) pc i (pair op (placedLine plan d op r)) ∧
      (view (lower plan scope d code).2 (lower plan scope d code).1.body)[i]? = some (pair op (placedLine plan d op r)) := by
  obtain ⟨valid,rfl⟩ := Array.getElem?_eq_some_iff.mp old
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp row
  obtain ⟨pre,post,part,_⟩ := section_ plan scope d code pc
  rw [getElem!_pos code pc valid,getElem!_pos d.body pc inside] at part
  let base := offset (entry plan d) (steps plan scope d code) pc
  have at_ : At (entry plan d) (steps plan scope d code) pc (base+pre.length) (pair code[pc] (placedLine plan d code[pc] d.body[pc])) := by
    refine ⟨Nat.le_add_right base pre.length,?_⟩
    change (steps plan scope d code pc)[base + pre.length - base]? = _
    rw [show base + pre.length - base = pre.length by omega,part]
    simp [parts]
  rw [(placed aligned plan scope).2]
  exact ⟨_,at_,at_.output valid⟩

end ViveProofs.Diagnostics.Sites.Fields
