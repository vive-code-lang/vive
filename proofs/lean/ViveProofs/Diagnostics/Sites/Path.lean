-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Allocation.Producer
import Vive.Core.Check.Contract
import Vive.Core.Check.Visible
import ViveProofs.CoreSyntax.Decode.Body

/-! The declaration and each intermediate signature supplied to
    resolution for a member of the final allocation. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core Check

structure Path (o : Admission.Origin) where
  input : Proc
  member : input ∈ o.source.procs
  interpreted : (input.nativeLeaf.isSome || input.isMethod) = false
  dispatched : Proc
  dispatch : Check.dispatch o.scope input = .ok dispatched
  matched : Proc
  results : MatchResults
  match_ : matchCalls o.source.records o.scope dispatched = .ok (matched,results)
  prepared : Elaboration.Body
  prepare : Elaboration.prepare o.source o.scope o.raw.methods matched results = .ok prepared
  code : Array Instr
  resolved : (Admission.resolution o.source o.scope (o.scope.apply prepared)).code = .ok code

variable {o : Admission.Origin}

def Path.resolver (s : Path o) := Admission.resolution o.source o.scope (o.scope.apply s.prepared)

def Path.placement (s : Path o) := PlaceOperands.lower s.prepared.places o.scope s.resolver.decl s.code

def Path.placed (s : Path o) : Admission.Body := ⟨s.placement.1,s.placement.2,[]⟩

def Path.candidate (s : Path o) := o.candidate s.placed

/-- The placed and resolved frames expose the same argument and local names. -/
theorem Path.scope (s : Path o) :
    Admission.frameContract s.candidate.input = Admission.frameContract s.resolver.input := by
  have same : Admission.frameContract s.candidate.decl = Admission.frameContract s.resolver.decl :=
    s.placed.elaborate_frame.trans Admission.placed_frame
  have names (d : Proc) :
      Admission.frameContract (ValueInputs.bodyScope d) = ValueInputs.bodyScope (Admission.frameContract d) := by
    unfold Admission.frameContract Admission.contract ValueInputs.bodyScope
    split <;> rfl
  change _ = Admission.frameContract (ValueInputs.bodyScope s.resolver.decl)
  rw [Admission.Body.input,names,names,same]

theorem Path.visible (s : Path o) (frame : o.Frame q s.candidate) :
    Admission.frameDecl (ValueInputs.bodyScope q.decl) =
      Admission.frameDecl {s.resolver.input with body := s.candidate.input.body} := by
  have rows {a b : Proc} (h : Admission.frameContract a = Admission.frameContract b) :
      Admission.frameDecl a = Admission.frameDecl {b with body := a.body} := by
    have same := congrArg (fun d => Admission.frameDecl {d with body := a.body}) h
    exact same
  exact frame.visible.trans (rows s.scope)

theorem Path.read (s : Path o) : Admission.resolveBody o.source o.scope o.raw.methods s.input = .ok s.placed := by
  simp only [Admission.resolveBody,Admission.withOperands,Admission.finishFrame,s.interpreted,Bool.false_eq_true,if_false,s.dispatch,s.match_,s.prepare,s.resolved,
    bind,Except.bind,pure,Except.pure]
  rfl

theorem Path.decoded (s : Path o) : CoreSyntax.Decode.Rows s.resolver s.code := CoreSyntax.Decode.decoded _ s.resolved

theorem resolvedPath {o : Admission.Origin} (member : d ∈ o.source.procs)
    (run : Admission.resolveBody o.source o.scope o.raw.methods d = .ok b) :
    ((o.candidate b).code = #[] ∧ (o.candidate b).decl.body = d.body) ∨ ∃ s : Path o, s.placed = b := by
  unfold Admission.resolveBody at run
  by_cases external_ : d.nativeLeaf.isSome || d.isMethod
  · left
    simp only [if_pos external_] at run
    repeat' split at run
    all_goals
      cases Except.ok.inj run
      simp [Admission.Origin.candidate,Admission.Body.elaborate,external_]
  right
  simp only [if_neg external_,pure_bind] at run
  obtain ⟨sent,send,run⟩ := Result.bind_ok run
  obtain ⟨⟨matched,results⟩,cases_,run⟩ := Result.bind_ok run
  obtain ⟨prepared,ready,run⟩ := Result.bind_ok run
  obtain ⟨code,ops,run⟩ := Result.bind_ok run
  exact ⟨⟨d,member,Bool.eq_false_iff.mpr external_,sent,send,matched,results,cases_,prepared,ready,code,ops⟩,Except.ok.inj run⟩

/-- Every actually allocated instruction has a complete source
    elaboration path. Foreign and method declarations carry no code. -/
theorem path {i : Nat} (accepted : o.Produces p concrete excluded checked) (member : q ∈ checked.procs)
    (present : q.code[i]? = some ins) : ∃ s : Path o, o.Frame q s.candidate := by
  obtain ⟨sig,member,b,read_,h⟩ := accepted.frame member
  rcases resolvedPath member read_ with ⟨no,_⟩|⟨s,rfl⟩
  · obtain ⟨r,conflict⟩ := h.reads i
    simp [no,present] at conflict
  · exact ⟨s,h⟩

end ViveProofs.Diagnostics.Sites
