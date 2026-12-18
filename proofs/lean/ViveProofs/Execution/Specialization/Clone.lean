-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Operands
import Vive.Core.Check.Declared.Working.Published
import ViveProofs.Execution.Specialization.Reified
import ViveProofs.Typing.Producer.Clones
import ViveProofs.Execution.Specialization.Issued
import ViveProofs.Typing.Producer.Operands

/-! The cloned body contains ordinary commands, with each surviving comparison referring to a declared word. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open KeyLower ValueInputs
open Diagnostics.Clone (Blocks)
open Diagnostics.Specialization (raw)
open ViveProofs.Typing.Producer (produced_operands)
open ViveProofs.Typing.Producer.Clones (concrete)

def Reifiable (q : CheckedProc) := ∀ bs {pc : Nat} {ins}, q.code[pc]? = some ins →
  (RetainsText ins → Ground (SpecializedWord q.decl bs) (raw q.decl.body[pc]!)) ∧
  Ordered (SpecializedWord q.decl bs) (bodyScope q.decl) bs ins

theorem reifiable {o : Admission.Origin} (ok : o.Produces src mode p) (mem : q ∈ p.procs) : Reifiable q := by
  intro bs pc ins issued
  constructor
  · exact fun keep => (text ok mem issued keep).mono (fun _ h => h.specialized)
  unfold Ordered
  dsimp only
  split <;> try trivial
  all_goals
    intro ty
    obtain ⟨_,_,made,types⟩ := produced_operands ok mem (localProc ok mem issued)
    obtain t | bad := (made.allocated_types (types {})).1 issued
    · have fit := t.2.1
      operand_facts at fit
      first
      | exact ordered fit.2.1 ty
      | refine ⟨ordered fit.2 ty,ordered fit.1 ?_⟩
        have same := t.1
        simp only [Typing.Shape] at same
        have boundType (x : Nat) (h : x < q.decl.slots.length) :
            (slotAt (bodyScope q.decl) x).ty = (Typing.env p q.decl {}).ty x := by
          rw [slotAt_eq,Admission.layout_ty (Admission.bodyScope_layout _)]
          simp [Typing.Env.ty,Typing.Env.slot,Typing.env,h]
        rw [boundType _ fit.1,←same,←boundType _ fit.2]
        exact ty
    contradiction

private theorem appends (chain : Blocks leaves src bs emit pending locals start final labels rows) : locals <+: final := by
  induction chain with
  | nil => exact ⟨[],by simp⟩
  | cons _ _ ih => exact List.IsPrefix.trans ⟨_,rfl⟩ ih

private theorem commands {q : CheckedProc} (source : Reifiable q) (reach : q.reachable = .ok live)
    (chain : Blocks leaves q.decl.body bs (reifyInstruction plan (bodyScope q.decl) bs) live xs start ys labels rows)
    (mem : line ∈ rows) : Ground (SpecializedWord q.decl bs) line.words := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  obtain ⟨ins,pc,site⟩ := chain.locate hit
  have op := ((CheckedProc.reachable_iff reach).mp site.position.1).2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,run,inc⟩ := site
  obtain ⟨tokens,cmp⟩ := source bs op
  exact reified tokens cmp run (List.mem_of_getElem? inc)

theorem mapped_layout {d to_ : Proc} (a : to_.args = d.args.map (concrete bs)) (b : to_.locals = d.locals.map (concrete bs) ++ fresh)
    (v : to_.valueInputs = d.valueInputs) (s : to_.stagedResults = d.stagedResults) :
    (layout d).map (mapped bs) <+: layout to_ := by
  unfold layout
  rw [a,b,v,s]
  refine ⟨fresh.map (private_ d.valueInputs d.stagedResults),?_⟩
  simp only [List.map_append,List.map_map,Function.comp_def,List.append_assoc]
  rfl

private theorem complete {d : Proc} {q : CheckedProc} (source : Reifiable q) (reach : q.reachable = .ok live)
    (args : d.args = q.decl.args.map (concrete bs)) (values : d.valueInputs = q.decl.valueInputs)
    (staged : d.stagedResults = q.decl.stagedResults)
    (chain : Blocks leaves q.decl.body bs (reifyInstruction plan (bodyScope q.decl) bs) live
      (q.decl.locals.map (concrete bs)) 0 d.locals labels d.body.toList) : Draft d := by
  obtain ⟨rest,locals⟩ := appends chain
  have holds := mapped_layout args locals.symm values staged
  exact .inr (.inr (fun l mem => (commands source reach chain (Array.mem_toList.mpr mem)).mono (fun _ w => w.cloned holds)))

private theorem registered {d q : Proc} (source : Working.Registered q)
    (args : d.args = q.args.map (concrete bs)) (values : d.valueInputs = q.valueInputs)
    (staged : d.stagedResults = q.stagedResults) : Working.Registered d := by
  simp only [Working.Registered,args,values,staged,List.map_map,Function.comp_def]
  exact source

def Origin (q : CheckedProc) := Reifiable q ∧ Working.Registered q.decl

theorem clone_ground (run : clone (.build p named key) fallback inst symbol = .ok v) (source : ∀ q ∈ p.procs, Origin q) :
    Draft v ∧ Working.Registered v := by
  unfold clone at run
  obtain ⟨q,hit,run⟩ := bind_ok run
  obtain ⟨prep,names_⟩ := source q (procedure_member hit)
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    exact ⟨.inl (by assumption),registered (bs:=q.decl.params.zip inst.types) names_ rfl rfl rfl⟩
  simp only [pure_bind] at run
  split at run
  · cases run
    exact ⟨.inr (.inl rfl),names_⟩
  obtain ⟨live,issued,run⟩ := bind_ok run
  obtain ⟨⟨ls,labels,body⟩,visit_,run⟩ := bind_ok run
  obtain ⟨_,_,_,rows,chain⟩ := Diagnostics.Clone.expand visit_
  cases run
  refine ⟨?_,registered (bs:=q.decl.params.zip inst.types) names_ rfl rfl rfl⟩
  apply complete (leaves:= privateLeaves p.procedure named) (bs:=q.decl.params.zip inst.types) (plan:=.build p named key) prep issued
  all_goals try rfl
  change Blocks _ _ _ _ _ _ _ _ _ body.toList
  rw [rows]
  exact chain

end ViveProofs.Execution.Specialization
