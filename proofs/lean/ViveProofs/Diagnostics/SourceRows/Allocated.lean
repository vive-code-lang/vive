-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Dispatch
import ViveProofs.Diagnostics.SourceRows.Patterns
import ViveProofs.Diagnostics.SourceRows.Elaborate
import ViveProofs.Diagnostics.SourceRows.Refusals
import ViveProofs.Diagnostics.Sites.FaultRow

/-! VC-018. Connect each allocated row and each reported host fault to the selected signature. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Sites

theorem resolver {o : Admission.Origin} (s : Path o) : Carries s.input s.resolver.decl := by
  have start := (dispatched s.dispatch).trans (matched s.match_)
  have ready := start.trans (prepared s.prepare)
  have final := ready.trans (expanded s.prepared.decl)
  exact ⟨final.location,final.rows⟩

private theorem transfer (slots : Array Slot) (site : String) (op : Op) :
    Generated site (Fields.transfer slots site op).2 := by
  refine ⟨rfl,?_⟩
  simp only [Fields.transfer,Fields.line,Line.words,Vive.Source.Instruction.words]
  split <;> simp

private theorem release (made : Loans.Release plan site item) : Generated site item.2 := by
  refine ⟨made.location,?_⟩
  cases made <;> simp [Loans.endLine,Loans.octetLine,Line.words,Vive.Source.Instruction.words]

private theorem field (assignment : Fields.Origin plan scope d code i item) : Source d item.2 := by
  cases assignment with
  | parameter op _ eq => rw [eq]; exact .header (transfer ..)
  | instruction pc ins row _ at_ _ written =>
    rcases written with rfl|⟨op,rfl⟩
    · exact .body pc at_ (.refl _)
    · exact .body pc at_ (.new (transfer ..))

theorem route (r : Route s idx item) : Source s.input item.2 := by
  apply (resolver s).trace
  cases r with
  | placed made => exact field made
  | lifetime _ _ _ _ _ _ _ prior _ rel => exact (field prior).new (release rel)

/-- Every allocated PC has a row rooted either in the signature's
    header or one of its body positions. Only ordinary, generated
    instructions can take their position from the header. -/
theorem allocated (selected : Allocated o q i ins) :
    ∃ s : Path o, o.Frame q s.candidate ∧ ∃ row, q.decl.body[i]? = some row ∧ Source s.input row := by
  obtain ⟨s,frame,prior,line,_,written,origin,_⟩ := selected
  exact ⟨s,frame,line,written,route origin⟩

/-- A fault in the published graph has its entire source row in the
    selected input signature before dispatch and call elaboration. -/
theorem fault {o : Admission.Origin} {pc : Nat} (accepted : o.Produces input concrete excluded graph)
    (member : q ∈ graph.procs) (at_ : q.code[pc]? = some .fault) :
    ∃ s : Path o, o.Frame q s.candidate ∧ ∃ (idx : Nat) (row : Line),
      s.input.body[idx]? = some row ∧ row.words = ["fault"] ∧ q.decl.body[pc]? = some row := by
  obtain ⟨s,frame,j,row,src,_,words,found,_⟩ := finished accepted member at_ rfl
  obtain ⟨idx,hit⟩ := ((resolver s).rows row (Array.mem_of_getElem? src)).fault words
  exact ⟨s,frame,idx,row,hit,words,found⟩

theorem signature (site : Sites.FaultRow input root target pc) :
    ∃ idx : Nat, site.path.input.body[idx]? = some site.line :=
  ((resolver site.path).rows site.line (Array.mem_of_getElem? site.original)).fault site.words

end ViveProofs.Diagnostics.SourceRows
