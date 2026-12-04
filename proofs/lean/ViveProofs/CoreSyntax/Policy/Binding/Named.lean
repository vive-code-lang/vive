-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Visibility
import ViveProofs.CoreSyntax.Policy.Binding.Providers
import ViveProofs.CoreSyntax.Policy.Binding.Children
import ViveProofs.CoreSyntax.Policy.Binding.Defaults
import ViveProofs.CoreSyntax.Policy.Transport.Checked

/-! Forward correspondence from a supplied declaration to the
    named body in the closed checker. Record the two transformations
    that can change a direct invocation before body preparation. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open Transport (Direct Ordinary)

def Single (d : Proc) := d.floatFamily = false ∨ d.params = []
def Eligible (d : Proc) := d.byteMap = none ∧ Ordinary d ∧ Single d

private theorem single (h : profile dst = profile src) (s : Single src) : Single dst := by
  have shape := congrArg Profile.family h
  have args := congrArg Profile.params h
  change dst.floatFamily = src.floatFamily at shape
  change dst.params = src.params at args
  simpa [Single,shape,args] using s

structure Linked (src dst : Proc) where
  caller : Proc
  before : Stage Rekey src caller
  after : Translated caller dst
  initial : offered caller = offered src
  available : Available (offered src) dst

theorem Linked.profile (h : Linked src dst) : Binding.profile dst = Binding.profile src :=
  h.after.header.trans h.before.header

theorem Linked.ordinary (h : Linked src dst) (source : Ordinary src) : Ordinary dst :=
  (congrArg Profile.external h.profile).trans source

structure Link (caller : Proc) (src out : Line) where
  prior : Line
  renamed : Rekey src prior
  lowered : Shift caller prior out

theorem Link.direct (l : Link caller src out) (h : Direct src) : Direct out :=
  l.lowered.direct (l.renamed.direct h)

theorem Link.original (l : Link caller src dst) (read : src.content.call? = .ok (some inv)) :
    ∃ v, dst.content.call? = .ok (some v) ∧ v.edge = inv.edge ∧ v.binding.grants = inv.binding.grants := by
  obtain ⟨pre,rel,step_⟩ := l
  obtain ⟨pending,got,bound,edge⟩ := rel.forward read
  have grants := congrArg Vive.Source.Call.grants bound
  cases step_ with
  | same => exact ⟨pending,got,edge.symm,grants.symm⟩
  | @send _ _ key _ _ s =>
    have e := Option.some.inj (Except.ok.inj (got.symm.trans s.read))
    rw [e] at edge grants
    have entered := congrArg Line.content s.issued
    exact ⟨Children.rewrite s.inv key s.args,by rw [entered]; rfl,edge.symm,grants.symm⟩

theorem Link.location (l : Link caller src out) : out.location = src.location := by
  have same := congrArg Line.location l.renamed.sameLine
  exact l.lowered.location.trans same

theorem Linked.row {i : Nat} (h : Linked src dst) (at_ : src.body[i]? = some ln) (plain : Direct ln) :
    ∃ (j : Nat) (out : Line), dst.body[j]? = some out ∧ Nonempty (Link h.caller ln out) := by
  obtain ⟨_,middle,pos,pre⟩ := h.before.at_index at_ plain
  obtain ⟨j,target,seen,post⟩ := Stage.at_index h.after pos (pre.direct plain)
  exact ⟨j,target,seen,⟨⟨middle,pre,post⟩⟩⟩

theorem installed (t : Admission.ScopeTrace src false hs memo b) (mem : d ∈ src.procs)
    (plain : d.byteMap = none) : ∃ placed ∈ t.localScope.procs, Nonempty (Linked d placed) := by
  obtain ⟨initial,here,read⟩ := Result.mapM_keeps t.expand mem
  obtain ⟨caller,present,rename,args⟩ := provider_slots t.providers here
  have prior := (expanded read plain).then_ rename
  have names : offered caller = offered d := by
    calc
      _ = offered initial := by simp only [offered,args]
      _ = offered d := expanded_names read plain
  obtain ⟨revised,member,carry,vis⟩ := child_slots t.split present
  have slots : Available (offered d) revised := by
    cases vis with
    | inl eq => apply offered_of; rw [←names]; simp only [offered,eq]
    | inr hidden => exact .inl (Children.Implicit.hidden _ hidden)
  let placed := t.localScope.installed revised
  have add : placed ∈ t.localScope.procs := by
    rw [(ProcedureScope.bind_lexical t.bind).ordered]
    exact List.mem_map_of_mem member
  have keep : Kept revised placed := by
    unfold placed
    rw [ProcedureScope.installed_shape t.bind member]
    exact Kept.same rfl rfl
  have available : Available (offered d) placed := by
    unfold placed
    rw [ProcedureScope.installed_shape t.bind member]
    exact slots
  exact ⟨placed,add,⟨⟨caller,prior,Stage.then_ carry keep (fun _ _ active s => s.direct active),names,available⟩⟩⟩

theorem bound (t : Admission.ScopeTrace src false hs memo b) (mem : d ∈ src.procs)
    (proc : Eligible d) : ∃ dst ∈ b.source.procs, Nonempty (Linked d dst) := by
  obtain ⟨placed,add,⟨l⟩⟩ := installed t mem proc.1
  obtain ⟨dst,pub,eq⟩ := t.published placed add (single l.profile proc.2.2)
  have final : Kept placed dst := by
    unfold Admission.Preserved at eq
    rw [eq]
    exact Kept.same rfl rfl
  have avail : Available (offered d) dst := by
    unfold Admission.Preserved at eq
    rw [eq]
    exact l.available
  exact ⟨dst,pub,⟨⟨l.caller,l.before,Stage.then_ l.after final (fun _ _ active s => s.direct active),l.initial,avail⟩⟩⟩

structure Published (input : Program) (g : Checked) (d : Proc) where
  member : d ∈ input.procs
  context : Admission.Origin
  issued : context.Produces input false {} g
  selected : Proc
  linked : Linked d selected
  worker : Transport.Published context g selected

theorem publish (run : Vive.Core.check src = .ok g) (mem : d ∈ src.procs) (eligible : Eligible d) :
    Nonempty (Published src g d) := by
  obtain ⟨o,compiled,workers⟩ := Transport.checked run
  obtain ⟨b,at_,out,_⟩ := compiled.bound
  obtain ⟨trace⟩ := Admission.scope_trace at_
  obtain ⟨dst,present,⟨h⟩⟩ := bound trace mem eligible
  obtain ⟨target⟩ := workers dst (out ▸ present) (h.ordinary eligible.2.1)
  exact ⟨⟨mem,o,compiled,dst,h,target⟩⟩

theorem Published.identity (h : Published raw g d) :
    h.worker.proc.decl.origin = d.origin ∧ h.worker.proc.decl.params = d.params := by
  obtain ⟨origin,params⟩ := Prod.mk.inj (Prod.mk.inj h.worker.identity).2
  have path := congrArg Profile.origin h.linked.profile
  have ps := congrArg Profile.params h.linked.profile
  exact ⟨origin.trans path,params.trans ps⟩

theorem Published.defaults (p : Published raw g d) : Available (offered d) p.worker.path.matched := by
  unfold Available
  rw [entering,p.worker.source]
  exact p.linked.available

end ViveProofs.CoreSyntax.Policy.Binding
