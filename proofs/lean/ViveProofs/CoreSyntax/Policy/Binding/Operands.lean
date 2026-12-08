-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Frame

/-! Each operand of a checked restricted call begins in its
    authored binding prefix after group expansion and scalar
    forwarding. A physical permit points back to the same
    input at its source ordinal, including an omitted cut. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open CoreSyntax.Linked (AuthoredWorker PolicySite)
open Call.Forwarding (inputs actual atLine Selected formals)

private theorem actualName (a : Resolved.Argument resolve ps loc sig f slot) : formal slot = slot.name := by
  obtain ⟨name,_,_,binding,_⟩ := a.roles
  simp only [formal,binding,Resolved.binding]
  split
  · exact name.symm
  · rfl

private theorem boundNames (h : Resolved.Arguments resolve ps loc sig xs ys) : ys.map formal = ys.map (·.name) := by
  induction h with
  | nil => rfl
  | cons slot _ ih => simp only [List.map_cons,actualName slot,ih]

theorem lexical (w : AuthoredWorker ms v m d p) : offered p = formals p := by
  obtain ⟨raw,read,eq⟩ := w.typed.signature.2.1
  obtain ⟨_,map_,_⟩ := Resolved.origin_map w.source.frame raw
  unfold offered formals
  rw [eq,map_,List.map_map,List.map_map]
  exact boundNames read

variable {w : AuthoredWorker ms v m d p} {out : Published raw g p} {site : PolicySite w i row op dst args_}

abbrev OperandLayout (r : Receipt out site.emitted site.policy) :=
  Layout (sourceArgs site) r.result.route.choice.inputs r.request.binding.operands.isSome site.policy r.permits

theorem Receipt.sources (r : Receipt out site.emitted site.policy) : Nonempty (OperandLayout (site:=site) r) := by
  have rule := r.layout
  rw [lexical w,r.requested.2] at rule
  exact rule

theorem Receipt.checked (r : Receipt out site.emitted site.policy) (mono : p.params = []) :
    ∃ l : OperandLayout (site:=site) r,
      Resources r.result.review.trace.ctx r.result.review.app (permissions l.count site.policy) := by
  obtain ⟨l⟩ := r.sources
  exact ⟨l,by rw [←l.limit]; exact r.resources mono⟩

theorem OperandLayout.selected {r : Receipt out site.emitted site.policy} (l : OperandLayout (site:=site) r)
    (mem : q ∈ r.permits) (present : q.slot < r.result.route.choice.actuals.length) :
    ∃ a ∈ site.policy, q = physical l.count a ∧
      Selected (inputs (atLine site.previous) site.slots) op a ∧ ∃ input,
        (inputs (atLine site.previous) site.slots)[a.slot]? = some input ∧
        r.result.route.choice.inputs[q.slot]? = some (actual dst (atLine site.previous).body.size input) := by
  rw [r.result.route.choice.arity] at present
  have hit := getElem?_pos r.result.route.choice.inputs q.slot present
  obtain ⟨a,old,_,eq,slot⟩ := l.origin mem hit
  rw [sourceArgs,List.getElem?_map] at slot
  obtain ⟨value,from_,same⟩ := Option.map_eq_some'.mp slot
  exact ⟨a,old,eq,site.supplied a old,value,from_,by rw [same]; exact hit⟩

end ViveProofs.CoreSyntax.Policy.Binding
