-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Inputs
import ViveProofs.Diagnostics.Dispatch

/-! The concrete body has already expanded its source dispatch and match directives. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Diagnostics.Dispatch (Plan applyPlan)

theorem Ground.excludes (ready : Ground w ws) (cmd : name ∈ heads) (other : name ≠ "value.cmp") :
    ws.headD "" ≠ name := by
  intro h
  obtain ⟨_,_,_,_,rfl,_⟩ := ready (h.symm ▸ cmd)
  exact other h.symm

private theorem absent {ws : List String} (ground_ : Ground w ws) : Vive.Source.Dispatch.parse? ws = .ok none := by
  have a : ws.headD "" ≠ "dispatch" := ground_.excludes (by simp [heads]) (by decide)
  have b : ws.headD "" ≠ "taildispatch" := ground_.excludes (by simp [heads]) (by decide)
  unfold Vive.Source.Dispatch.parse?
  split <;> first | rfl | contradiction

private theorem skip {site : Line} (ground_ : Ground w site.words) : Check.Dispatch.expand calls d pc site = .ok #[] := by
  unfold Check.Dispatch.expand
  rw [absent ground_]
  rfl

private theorem single (ground_ : Grounded d) (bound_ : pc < d.body.size)
    (run : Diagnostics.Dispatch.read scope d pc = .ok plan) : plan.blocks = #[] := by
  have row : d.body[pc]! ∈ d.body := by rw [getElem!_pos d.body pc bound_]; exact Array.getElem_mem _
  obtain ⟨_,issued,done⟩ := bind_ok run
  have no := skip (calls:=scope) (d:=d) (pc:=pc) (ground_ _ row)
  have eq := no.symm.trans (of_mapError issued)
  cases done
  exact (Except.ok.inj eq).symm

private theorem install_empty (plans : List Plan) (ok : ∀ p ∈ plans, p.blocks = #[]) : plans.foldl applyPlan d = d := by
  induction plans with
  | nil => rfl
  | cons p ps ih =>
    have nonce := ok p (.head _)
    have one : applyPlan d p = d := by simp [applyPlan,Check.Dispatch.install,nonce]
    rw [List.foldl_cons,one]
    exact ih (fun _ mem => ok _ (.tail _ mem))

theorem dispatched (h : Grounded d) (done : Check.dispatch s d = .ok out) : out = d := by
  obtain ⟨plans,run,_⟩ := Diagnostics.Dispatch.layout done
  rw [Diagnostics.Dispatch.dispatch_eq,run] at done
  cases Except.ok.inj done
  apply install_empty
  intro e mem
  obtain ⟨pc,in_,read⟩ := mapM_produced run mem
  exact single h (List.mem_range.mp in_) read

theorem match_empty (h : Grounded d) : matchCalls records scope d = .ok (d,{}) := by
  have nope : d.body.any (fun l => l.words.head? == some "match call") = false := by
    apply Array.any_eq_false.mpr
    intro i hi bad
    have no := (h _ (Array.getElem_mem hi)).excludes (name:="match call") (by simp [heads]) (by decide)
    obtain ⟨_,eq⟩ := List.head?_eq_some_iff.mp (eq_of_beq bad)
    apply no
    rw [eq]
    rfl
  simp [matchCalls,nope]; rfl

theorem matching {s : Diagnostics.Sites.Path o} (h : Batch o.source.procs) : s.matched = s.input ∧ s.results = {} ∧ Grounded s.input := by
  obtain ⟨_,native|ground_⟩ := h _ s.member
  · have no := s.interpreted
    simp [native] at no
  have matched := s.match_
  rw [dispatched ground_ s.dispatch,match_empty ground_] at matched
  exact ⟨(Prod.mk.inj (Except.ok.inj matched)).1.symm,(Prod.mk.inj (Except.ok.inj matched)).2.symm,ground_⟩

end ViveProofs.Execution.Specialization
