-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Body
import ViveProofs.CoreSyntax.Call.FrameInputs
import ViveProofs.CoreSyntax.Linked.Visibility

/-! A restricted physical call in an ordinary procedure has
    an assigned instruction in the typed worker. Its inputs
    come from the original row by the declared frame expansion,
    the byte-layout reader, and the scalar staging pass. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Module Declaration statement)
open Vive.Core (Proc)
open Vive.Frontend (Vocabulary locatedLine)
open Vive.Frontend.Body (Reader start)
open Call.Forwarding (FrameArgs Expanded Groups Staged Input before inputs atLine actual)
open Call.Permissions (Limits)

structure PolicySite {ms : List Module} {v : Vocabulary} {m : Module} {d : Declaration} {p : Proc}
    (w : AuthoredWorker ms v m d p) (i : Nat) (line : Vive.Source.Line) (op target : String) (args : List String) where
  original : d.body[i]? = some line
  statement : (Vive.Source.statement line.words).2 = op :: target :: args
  revised : Vive.Source.Line
  member : w.declaration.body[i]? = some revised
  terms : List String
  grouped : FrameArgs ms (m.file.getD "") d args terms
  call_ : (Vive.Source.statement revised.words).2 = op :: target :: terms
  previous : Reader
  prefix_ : Body.scan v.types.resolve v.records (v.byteFields w.input) (start (Body.header p))
    ((locatedBody w.input.path w.declaration).toList.take i) = .ok previous
  scope : Body.header (atLine previous) = Body.header p
  words : List String
  resolved : Expanded (v.byteFields w.input) (atLine previous) revised.content target terms words
  slots : List Input
  copies : Groups words slots
  policy : List Vive.Core.Effects.Permit
  permits : Limits ((inputs (atLine previous) slots).map Prod.fst) op policy
  pc : Nat
  emitted : Vive.Core.Line
  present : p.body[pc]? = some emitted
  address : w.assigned i pc emitted
  attached : Staged (atLine previous).body.size
    {(locatedLine (m.file.getD "") line) with effectLimit := some policy} target slots emitted

theorem AuthoredWorker.policy {i : Nat} (w : AuthoredWorker ms v m d p) (hit : d.body[i]? = some ln)
    (words : (statement ln.words).2 = op :: target :: args) (perm : op.startsWith "call.permit[") : Nonempty (PolicySite w i ln op target args) := by
  obtain ⟨row,terms,new_,same,shape,frame⟩ := Call.Forwarding.frame_args w.mapped hit words perm
  obtain ⟨_,_,_,r,hdr⟩ := w.typed.header
  unfold BodyRead at r
  rw [←hdr] at r
  have text : (locatedBody w.input.path w.declaration)[i]? = some (locatedRow w.input.path w.declaration i row) := by
    simp [new_]
  obtain ⟨s,pc,l,read_,hdr_,put,issued,us,layout,slots,ps,g,ls,loc,rest⟩ := Call.Forwarding.read_at text shape perm r
  have position : (locatedLine w.input.path row).location = (locatedLine (m.file.getD "") ln).location := by
    simp only [locatedLine,same.number,same.file,w.path]
  exact ⟨⟨hit,words,row,new_,terms,frame,shape,s,read_,hdr_,us,layout,slots,g,ps,ls,pc,l,issued,put,loc.trans position,rest⟩⟩

theorem PolicySite.supplied (h : PolicySite w i ln op target args) :
    ∀ bound ∈ h.policy, Call.Forwarding.Selected (inputs (atLine h.previous) h.slots) op bound :=
  Call.Forwarding.selected h.permits

theorem PolicySite.operands (h : PolicySite w i ln op target args) :
    ∃ ws, Call.Forwarding.Delivered h.emitted target ws ∧
      (Vive.Source.Call.parse ws).operands.getD (Call.Forwarding.formals (atLine h.previous)) =
        (inputs (atLine h.previous) h.slots).map (actual target (atLine h.previous).body.size) := by
  exact ⟨_,h.attached.2.2,by rw [Call.Forwarding.applied]⟩

theorem PolicySite.bound (h : PolicySite w i ln op target args) (read : h.emitted.content.call? = .ok (some inv)) :
    inv.target = target ∧ inv.binding.operands.getD (Call.Forwarding.formals (atLine h.previous)) =
      (inputs (atLine h.previous) h.slots).map (actual target (atLine h.previous).body.size) := by
  obtain ⟨_,given,supplied⟩ := h.operands
  obtain ⟨name,binding⟩ := given.read read
  exact ⟨name,by rw [binding,supplied]⟩

theorem PolicySite.policy_eq (h : PolicySite w i ln op target args) : h.emitted.effectLimit = some h.policy :=
  h.attached.2.1

theorem PolicySite.read (h : PolicySite w i ln op target args) :
    Vive.Core.Effects.parseLimit op ((inputs (atLine h.previous) h.slots).map Prod.fst) = .ok h.policy :=
  Call.Permissions.limit_iff.mpr h.permits

end ViveProofs.CoreSyntax.Linked
