-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Resolve
import ViveProofs.Typing.Producer.Calls
import ViveProofs.Typing.Producer.Generated
import ViveProofs.Typing.Allocation

/-! The primitive opcode decoder is independent of callable lookup.
    Interpret it in a scope without callees to rule out an invocation
    in that branch. Each emitted call then comes from preparation. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Check Vive.Core.Typing Diagnostics.Sites
open Check.OperandScope

private theorem no_call (p : Program) (d : Proc) :
    resolveOp p (ofProc d) words ≠ .ok (.call n ts args ws) := by
  let c : Checked := {records := p.records,procs := []}
  let g := env c d {}
  have m : Matched (ofProc d) g := matching_self d
  have same (i) : (ofProc d).slot i = g.slot i := by
    cases h : d.slots.toArray[i]? <;> simp [g,env,Env.slot,OperandScope.slot,ofProc,getElem!_def,h]
  have roots : RootNames (ofProc d) g := by
    intro k i j hit own
    rw [←same,←same,(m.index hit).2]
    exact own
  have width : (ofProc d).decl.slots.length = g.slots.size := by simp [ofProc,g,env]
  have spell := m.resolve (p := p) (words := words) roots width rfl rfl
  intro found
  unfold Result.Ensures at spell
  rcases spell _ found with typed | unresolved
  · obtain ⟨_,x,_⟩ := typed.1
    contradiction
  · contradiction

variable {o : Admission.Origin} {s : Path o}

private theorem control_no_call : ¬CoreSyntax.Decode.Control label words (.step (.call n ts args ws) y no) := by
  intro h
  cases h

private theorem lexical (ok : o.Produces input mode excluded p) (made : o.Frame q s.candidate)
    (hit : s.code[(pc : Nat)]? = some (.step (.call n ts args ws) yes no)) :
    HasOperands (env p q.decl plan) (.call n ts args ws) := by
  obtain ⟨bound,here⟩ := Array.getElem?_eq_some_iff.mp hit
  have issue := (s.decoded.row pc bound).1
  rw [here] at issue
  change CoreSyntax.Decode.Resolution _ _ _ _ _ _ (s.prepared.callAt pc) _ at issue
  cases result : s.prepared.callAt pc <;> rw [result] at issue
  · rcases issue with control | ⟨_,_,_,_,_,primitive,_,_,_,eq⟩
    · exact (control_no_call control).elim
    cases eq
    unfold CoreSyntax.Decode.Primitive at primitive
    split at primitive
    · exact (no_call _ _ primitive).elim
    · obtain ⟨_,_,_,_,_,impossible⟩ := primitive
      contradiction
  rename_i pair_
  obtain ⟨chosen,edge⟩ := pair_
  obtain ⟨_,_,_,eq⟩ := issue
  cases eq
  exact prepared_call ok s made result

theorem raw_call (ok : o.Produces input mode excluded p) (made : o.Frame q s.candidate)
    (hit : s.candidate.code[(pc : Nat)]? = some (.step (.call n ts args ws) yes no)) :
    HasOperands (env p q.decl plan) (.call n ts args ws) := by
  have row : pc < s.candidate.decl.body.size := by rw [←s.candidateWidth]; exact (Array.getElem?_eq_some_iff.mp hit).1
  have path := s.route (get hit (getElem?_pos _ pc row))
  cases path with
  | placed site =>
    rcases Path.field_operands (plan := plan) ok made site with done | ⟨_,_,_,prior⟩
    · exact done
    exact lexical ok made prior
  | lifetime _ _ _ _ _ _ _ _ _ inserted => cases inserted

private theorem previous {r : ReadMap}
    (h : r.instruction ins = .step (.call n ts args ws) y no) :
    ∃ original, ins = .step (.call n ts args original) y no := by
  cases ins <;> try contradiction
  rename_i op _ _
  simp only [ReadMap.instruction,IR.Instruction.step.injEq] at h
  obtain ⟨h,rfl,rfl⟩ := h
  cases op <;> try contradiction
  case call =>
    simp only [ReadMap.instruction,ViveProofs.Typing.Allocation.map_call] at h
    cases h
    exact ⟨_,rfl⟩
  case destination op | object op | host op | protocol op | bank op => cases op <;> simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id] at h
  all_goals simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id] at h

/-- Both the type and argument lists have exactly the arity of the
    callee selected by public name. This includes suppressed sites. -/
theorem produced_arity (ok : o.Produces input mode excluded p) (member : q ∈ p.procs)
    (hit : q.code[(pc : Nat)]? = some (.step (.call n ts args ws) y no)) :
    ∃ f, p.findProc? n = some f ∧ ts.length = f.decl.params.length ∧ args.length = f.decl.args.length := by
  obtain ⟨s,frame⟩ := path ok member hit
  obtain ⟨r,remap⟩ := frame.reads pc
  obtain ⟨_,src,op⟩ := Option.map_eq_some'.mp (remap.symm.trans hit)
  obtain ⟨_,rfl⟩ := previous op
  obtain ⟨decl,found,app⟩ := (raw_call (plan := {}) ok frame src).1
  obtain ⟨f,got,rfl⟩ := Option.map_eq_some'.mp found
  exact ⟨f,got,app.1,app.2.1⟩

end ViveProofs.Typing.Producer
