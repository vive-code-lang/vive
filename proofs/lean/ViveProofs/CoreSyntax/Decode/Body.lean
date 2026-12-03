-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Decode.Bounds
import ViveProofs.Diagnostics.Resolution

/-! The actual body-resolution pass decodes one instruction per PC
    after declaration elaboration. Its label table, operation reader,
    prepared calls and read-only rules determine the complete graph. -/
namespace ViveProofs.CoreSyntax.Decode
open Vive.Core

private theorem scope_labels (d : Proc) : (ValueInputs.bodyScope d).labels = d.labels := by
  unfold ValueInputs.bodyScope
  split <;> rfl

theorem label_index (p scope prepared) :
    (Admission.resolution p scope prepared).labels = index (Check.expandRefusals prepared.decl).labels := by
  simp only [Admission.resolution,scope_labels]

def Decoded (r : Admission.Resolution) (pc : Nat) (line : Line) (ins : Instr) :=
  Resolution r.program r.operands r.labels r.prepared.decl.body.size pc line (r.prepared.callAt pc) ins ∧
  r.readOnly? line ins = none

theorem instruction_iff (r : Admission.Resolution) : r.instruction pc line = .ok ins ↔ Decoded r pc line ins := by
  unfold Decoded Admission.Resolution.instruction
  rw [← resolveLine_iff]
  dsimp only
  cases Check.resolveLine r.program r.operands r.labels r.prepared.decl.body.size pc line (r.prepared.callAt pc) with
  | error e => simp [Check.atStatement,Except.mapError,bind,Except.bind]
  | ok out =>
    cases same : r.readOnly? line out <;> simp [Check.atStatement,Except.mapError,bind,Except.bind,same,pure,Except.pure]
    all_goals rintro rfl; simp [same]

structure Rows (r : Admission.Resolution) (code : Array Instr) : Prop where
  length : code.size = r.decl.body.size
  row : ∀ pc (h : pc < code.size), Decoded r pc (r.decl.body[pc]'(length ▸ h)) code[pc]

theorem decoded (r : Admission.Resolution) (done : r.code = .ok code) : Rows r code := by
  obtain ⟨size,at_⟩ := Diagnostics.Resolution.code_result r done
  refine ⟨size,?_⟩
  intro pc h
  obtain ⟨line,src,ins⟩ := at_ pc _ (Array.getElem?_eq_getElem h)
  obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp src
  exact (instruction_iff r).mp ins

theorem Rows.at_index (h : Rows r code) {pc : Nat} (source : r.decl.body[pc]? = some line) :
    ∃ ins, code[pc]? = some ins ∧ Decoded r pc line ins := by
  obtain ⟨fit,rfl⟩ := Array.getElem?_eq_some_iff.mp source
  have at_ : pc < code.size := h.length.symm ▸ fit
  exact ⟨_,Array.getElem?_eq_getElem at_,h.row pc at_⟩

theorem Rows.unique (a : Rows r left) (b : Rows r right) : left = right := by
  apply Array.ext (a.length.trans b.length.symm)
  intro i h k
  exact Except.ok.inj (((instruction_iff r).mpr (a.row i h)).symm.trans ((instruction_iff r).mpr (b.row i k)))

theorem code_iff (r : Admission.Resolution) : r.code = .ok code ↔ Rows r code := by
  refine ⟨decoded r,?_⟩
  intro rows
  cases got : r.code with
  | ok out => rw [(decoded r got).unique rows]
  | error e =>
    obtain ⟨pc,line,_,_,failed⟩ := (Diagnostics.Resolution.error_iff r).mp got
    obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp failed.first.found
    have ok := (instruction_iff r).mpr (rows.row pc (rows.length.symm ▸ inside))
    have err := failed.first.failure
    simp [Diagnostics.Resolution.step,ok,bind,Except.bind,pure,Except.pure] at err

theorem Rows.bounded (rows : Rows r code) (names : LabelBounds r.labels r.decl.body.size)
    (fits : r.prepared.decl.body.size ≤ r.decl.body.size) :
    ∀ ins ∈ code, Bounded code.size ins := by
  intro ins mem
  obtain ⟨pc,h,rfl⟩ := Array.mem_iff_getElem.mp mem
  have op := (rows.row pc h).1
  have at_ := resolve_bounded (resolveLine_iff.mpr op) names fits
  exact rows.length.symm ▸ at_

end ViveProofs.CoreSyntax.Decode
