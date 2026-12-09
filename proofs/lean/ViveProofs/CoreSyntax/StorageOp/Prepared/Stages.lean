-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Direct
import ViveProofs.CoreSyntax.StorageOp.Prepared.Finish
import ViveProofs.CoreSyntax.StorageOp.Prepared.Dispatch
import ViveProofs.CoreSyntax.StorageOp.Prepared.Match
import ViveProofs.CoreSyntax.StorageOp.Prepared.Worker

/-! The original context flows through every stage of ordinary
    body resolution. The instruction grammar is stated at each
    prepared source PC before failure edges are rewritten. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core
open Admission (resolution resolveBody)
open Ebnf (Reference Accepts)

def Regular (d : Proc) := (d.nativeLeaf.isSome || d.isMethod) = false

structure Stages (p : Program) (s : Admission.CallScope) (methods : MethodTable) (d : Proc) (out : Admission.Body) where
  sent : Proc
  selected : Proc
  results : Check.MatchResults
  input : Check.Elaboration.Body
  code : Array Instr
  dispatch : Check.dispatch s d = .ok sent
  calls : Check.matchCalls p.records s sent = .ok (selected,results)
  prepare : Check.Elaboration.prepare p s methods selected results = .ok input
  resolve : (resolution p s (s.apply input)).code = .ok code
  placed : Check.PlaceOperands.lower input.places s (resolution p s (s.apply input)).decl code = (out.decl,out.code)

theorem stages (plain : Regular d) (h : resolveBody p s methods d = .ok out) : Nonempty (Stages p s methods d out) := by
  unfold resolveBody at h
  unfold Regular at plain
  simp only [plain,Bool.false_eq_true,↓reduceIte,pure_bind] at h
  obtain ⟨sent,dispatch,h⟩ := Result.bind_ok h
  obtain ⟨⟨sel,names⟩,calls,h⟩ := Result.bind_ok h
  obtain ⟨input,prep,h⟩ := Result.bind_ok h
  obtain ⟨code,resolve,h⟩ := Result.bind_ok h
  cases h
  exact ⟨sent,sel,names,input,code,dispatch,calls,prep,resolve,rfl⟩

/-- Slot placement updates the instructions and their label positions.
    All other bindings still come from the resolved input. -/
theorem Stages.visible (z : Stages p s methods d out) :
    out.input = {(resolution p s (s.apply z.input)).input with body := out.decl.body, labels := out.decl.labels} := by
  let r := resolution p s (s.apply z.input)
  have placed : (Check.PlaceOperands.lower z.input.places s r.decl z.code).1 = out.decl :=
    congrArg Prod.fst z.placed
  change ValueInputs.bodyScope out.decl =
    {ValueInputs.bodyScope r.decl with body := out.decl.body, labels := out.decl.labels}
  have rows (d : Proc) (body : Array Line) (labels : List (String × Nat)) :
      ValueInputs.bodyScope {d with body, labels} = {ValueInputs.bodyScope d with body, labels} := by
    simp only [ValueInputs.bodyScope]
    split <;> rfl
  rw [←rows,←placed]
  unfold Check.PlaceOperands.lower
  split <;> rfl

theorem Stages.context (z : Stages p s methods d out) (env : FieldsNamed p.records) (start : Context d) :
    Context z.input.decl := by
  have mid := dispatched start z.dispatch
  apply prepared env (matched mid z.calls) _ z.prepare
  rw [(Admission.matched_frame z.calls).2]
  exact mid.slots.locals

def Rows (g : Grammar.Rules) (b : Check.Elaboration.Body) :=
  ∀ (pc : Nat) (ln : Line), b.decl.body[pc]? = some ln → ln.content = .text ln.words →
    Authored.Words ln.words → ln.literalTable = none → b.callAt pc = none → Accepts g Ebnf.StorageProc.op ln.words

theorem Stages.rows (z : Stages p s methods d out) (r : Reference md) (env : NominalNames p.records) (start : Context d) :
    Rows r.rules z.input := by
  have ctx := z.context env.fields start
  have deployed : Context (s.apply z.input).decl := by
    unfold Admission.CallScope.apply
    dsimp only
    split
    · apply ctx.relabel (Addresses.append ?_ ctx.labels)
      intro x mem token
      obtain ⟨⟨pc,op,edge⟩,_,has⟩ := List.mem_filterMap.mp mem
      dsimp only at has
      split at has <;> try contradiction
      split at has <;> try contradiction
      cases Option.some.inj has
      exact (Authored.spaced "after" (by unfold Authored.Bare; decide) ⟨_,rfl⟩ token).elim
    · exact ctx
  intro pc line at_ txt source plain none_
  have site := s.lineAt z.input pc
  have raw := s.callAt z.input pc
  rw [at_] at site
  rw [none_] at raw
  apply direct r env deployed z.resolve _ txt source plain raw
  by_cases fixed : s.closed.contains z.input.decl.name
  · simpa only [fixed,if_true,Option.map,Admission.routedLine,txt] using site
  · simpa only [if_neg fixed,Option.map,id] using site

theorem Stages.worker (z : Stages raw.program s methods d out) (r : Reference md)
    (built : Vive.Frontend.declarations ms = .ok raw) (authored : Linked.AuthoredWorker ms v m orig d) :
    Rows r.rules z.input :=
  z.rows r (nominalNames built) (Prepared.worker authored)

end ViveProofs.CoreSyntax.StorageOp.Prepared
