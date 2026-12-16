-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Dispatch
import ViveProofs.Diagnostics.SourceRows.Patterns
import ViveProofs.Diagnostics.SourceRows.Elaborate
import ViveProofs.Diagnostics.SourceRows.Refusals
import ViveProofs.Diagnostics.Sites.FaultRow
import ViveProofs.Diagnostics.Clone.Worker

/-! VC-018. Connect each allocated row and each reported host fault to the selected signature. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Sites

theorem resolver {o : Admission.Origin} (s : Path o) : Carries s.input s.resolver.decl := by
  have start := (dispatched s.dispatch).trans (matched s.match_)
  have ready := start.trans (prepared s.prepare)
  have final := (ready.trans (routing o.scope s.prepared)).trans (expanded _)
  exact ⟨final.location,final.rows⟩

private theorem transfer (slots : Array Slot) (site : String) (op : Op) :
    Generated site (Fields.transfer slots site op).2 := by
  refine ⟨rfl,?_⟩
  simp only [Fields.transfer,Fields.line,Line.words,Vive.Source.Instruction.words]
  split <;> simp

private theorem release (made : Loans.Release plan site item) : Generated site item.2 := by
  refine ⟨made.location,?_⟩
  cases made <;> simp [Loans.endLine,Loans.returnLine,Line.words,Vive.Source.Instruction.words]

private theorem field (assignment : Fields.Origin plan scope d code i item) : Source d item.2 := by
  cases assignment with
  | parameter op _ eq => rw [eq]; exact .header (transfer ..)
  | instruction pc ins row _ at_ _ written =>
    rcases written with rfl|⟨op,rfl⟩
    · exact .body pc at_ ⟨rfl,fun _ => rfl⟩
    · exact .body pc at_ (.new (transfer ..))

private theorem visible {b : Admission.Body} (ok : Carries d b.decl) : Carries d b.input := by
  have h := Clone.scope b.decl
  exact ⟨h.1.2.2.trans ok.location,h.2.symm ▸ ok.rows⟩

/-- Every row fed to flow checking belongs to a signature before
    resolving calls, inserting field transfers and ending loans.
    This includes rejected bodies and imported callee environments. -/
theorem candidate (ok : Admission.resolveBody p scope methods d = .ok b) :
    Carries d (b.elaborate callees quiet).input := by
  apply visible
  unfold Admission.resolveBody at ok
  by_cases foreign_ : d.nativeLeaf.isSome || d.isMethod
  · simp only [if_pos foreign_] at ok
    repeat' split at ok
    all_goals
      cases Except.ok.inj ok
      simp only [Admission.Body.elaborate,foreign_,if_true]
      exact ⟨rfl,(Carries.refl d).rows⟩
  simp only [if_neg foreign_,pure_bind] at ok
  obtain ⟨sent,send,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨worker,names⟩,patterns,ok⟩ := Result.bind_ok ok
  obtain ⟨prep,ready,ok⟩ := Result.bind_ok ok
  obtain ⟨code,read_,ok⟩ := Result.bind_ok ok
  let r := Admission.resolution p scope (scope.apply prep)
  have built := ((dispatched send).trans (matched patterns)).trans (prepared ready)
  have old := (built.trans (routing scope prep)).trans (expanded _)
  have prior : Carries d r.decl := ⟨old.location,old.rows⟩
  let moved := PlaceOperands.lower prep.places scope r.decl code
  let body : Admission.Body := ⟨moved.1,moved.2,[]⟩
  have same : body = b := Except.ok.inj ok
  rw [←same]
  have site := congrArg Proc.location
    ((body.elaborate_frame (callees := callees) (quiet := quiet)).trans Admission.placed_frame)
  refine ⟨site.trans prior.location,?_⟩
  intro row found
  let final := body.elaborate callees quiet
  change row ∈ final.decl.body at found
  obtain ⟨i,line⟩ := Array.mem_iff_getElem?.mp found
  have width := (CoreSyntax.Decode.decoded r read_).length
  have placed : body.code.size = body.decl.body.size := (Fields.placed width prep.places scope).1
  obtain ⟨size,origin⟩ := Sites.elaborated placed callees quiet
  have inside : i < final.code.size := by rw [size]; exact (Array.getElem?_eq_some_iff.mp line).1
  apply prior.trace
  cases origin _ _ (Sites.get (getElem?_pos final.code i inside) line) with
  | original before => exact field (Fields.atIndex width before)
  | inserted _ _ _ _ _ ins src _ made =>
    exact (field (Fields.atIndex width (Sites.get ins src))).new (release made)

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

/-- Each published fault retains its input signature row with the physical
    release order. Sites.finished traces that order to field placement. -/
theorem fault {o : Admission.Origin} {pc : Nat} (accepted : o.Produces input concrete graph)
    (member : q ∈ graph.procs) (at_ : q.code[pc]? = some .fault) :
    ∃ s : Path o, o.Frame q s.candidate ∧ ∃ (idx : Nat) (row : Line),
      (∃ original, s.input.body[idx]? = some original ∧ row = {original with priorities := row.priorities}) ∧
      row.words = ["fault"] ∧ q.decl.body[pc]? = some row := by
  obtain ⟨s,frame,j,row,src,_,words,found,_⟩ := finished accepted member at_ rfl
  have prior := (resolver s).rows row (Array.mem_of_getElem? src)
  have ordered : Follows row (s.placedLine .fault row) := ⟨rfl,fun _ => rfl⟩
  obtain ⟨idx,hit⟩ := (prior.follows ordered).fault words
  exact ⟨s,frame,idx,_,hit,words,found⟩

theorem signature (site : Sites.FaultRow input root target pc) :
    ∃ (idx : Nat) (original : Line), site.path.input.body[idx]? = some original ∧
      site.line = {original with priorities := site.line.priorities} :=
  ((resolver site.path).rows site.line (Array.mem_of_getElem? site.original)).fault site.words

end ViveProofs.Diagnostics.SourceRows
