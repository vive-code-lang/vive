-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Immediate
import Vive.Core.Check.Declared.HomeBodies
import Vive.Core.Check.Signatures
import ViveProofs.Diagnostics.Sites.Issued

/-! The field transfers inserted at entry and around each lowered
    operation refer to the exact typed partitions created by the
    issuing declaration. Existing instructions retain their operands
    when the pass redirects their edges. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core Check Typing
variable {checked : Checked} {o : Admission.Origin} {s : Path o}

/-- All partitions opened while preparing this body have the
    declared field types and distinct in-bounds slots in its
    published frame. -/
theorem Path.groups (s : Path o) (ok : o.Produces p concrete excluded checked)
    (made : o.Frame q s.candidate) : Homes.Groups (env checked q.decl plan) s.prepared.places := by
  obtain ⟨src,orig⟩ := Admission.matched_frame s.match_
  have prep := Homes.prepared src orig s.prepare
  have here : Homes.cells q.decl = Homes.cells s.placed.decl := Homes.retained made
  have eq : Homes.cells s.prepared.decl = Homes.frame (env checked q.decl plan).slots :=
    ((Homes.placed_cells o.source o.scope (o.scope.apply s.prepared) s.code).symm.trans here.symm)
  have lookup : SameLookup o.source.records checked.records := by rw [ok.records]; exact ok.lookup
  have pos : s.dispatched.layoutSite = q.decl.layoutSite := by
    have same := congrArg Proc.layoutSite made.signature_frame
    have head := congrArg Proc.layoutSite (Admission.resolveBody_contract s.read)
    have where_ : (Admission.declaredContract o.source.records s.input).layoutSite = s.input.layoutSite := by
      unfold Admission.declaredContract
      split <;> rfl
    exact (congrArg Proc.layoutSite (Admission.dispatch_frame s.dispatch)).trans (same.trans (head.trans where_)).symm
  apply prep.groups (Homes.Agrees.from_cells lookup pos eq)
  simp [Homes.Groups]

theorem Path.field_operands (ok : o.Produces p concrete excluded checked) (made : o.Frame q s.candidate)
    (site : s.fromField i (pair (.step op y n) row)) :
    (HasOperands (env checked q.decl plan) op ∧ OperandScope.Immediate (env checked q.decl plan) op) ∨ ∃ (pc yes no : Nat), s.code[pc]? = some (.step op yes no) := by
  obtain generated | lexical := Fields.Origin.operation site
  · refine .inl ⟨(s.groups ok made).operands generated,?_⟩
    obtain ⟨_,_,rfl|rfl⟩ := generated <;> trivial
  exact .inr lexical

end ViveProofs.Diagnostics.Sites
