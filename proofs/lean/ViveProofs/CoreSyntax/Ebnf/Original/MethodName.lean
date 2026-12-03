-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Methods
import ViveProofs.CoreSyntax.Linked.Source

/-! A typed method declaration is emitted from its physical
    method-name token after layout inference. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Source (Declaration)
open Vive.Core (Proc ProcedureName)
open Vive.Core.Syntax (RawProc)
open Vive.Frontend (Inputs Vocabulary declarations locatedLine procedure)
open Vive.Frontend.Inputs (classify worker)
open Header (bind_iff)

def MethodToken (words : List String) (s : String) :=
  ∃ hidden args, words = ProcedureLine.visibility hidden ++ "method" :: s :: args

theorem token_of_method (m : MethodPrefix d.header.words) (h : Vive.Source.Declaration.parseProcedure d = .ok p) :
    MethodToken d.header.words p.name := by
  obtain ⟨line,e,_,frame⟩ := (method_line d).mp ⟨m,h⟩
  refine ⟨line.hidden, Header.modifiers line.cold line.deadlockFree ++ line.args.words,?_⟩
  simp [←e,ProcedureLine.words,ProcedureLine.start,frame.1]

private def pending (path : String) (d : Declaration) (name : String) (sig : List String) : RawProc :=
  {header := locatedLine path d.header,name,sig,frame := d.procedure.map (·.frame),isPrivate := d.isPrivate,isMethod := true}

private theorem selects {d : Declaration} (h : MethodToken d.header.words s) (path : String) :
    ∃ sig, classify path d = .ok (.proc (pending path d s sig)) := by
  obtain ⟨v,sig,words⟩ := h
  have same : (locatedLine path d.header).words = ProcedureLine.visibility v ++ "method" :: s :: sig := words
  refine ⟨sig,?_⟩
  cases v <;> simp [classify,worker,Declaration.words,same,words,ProcedureLine.visibility] <;> rfl

def MethodIdentity (n : ProcedureName) (p : Proc) :=
  p.name = n.name ∧ p.params = n.params ∧ p.isMethod ∧
    p.keyParams = n.keyParams ∧ p.orderParams = n.orderParams ∧ p.floatFamily = n.floatFamily

private theorem typed {v : Vocabulary} (ok : Linked.read v f (pending path d s args) = .ok p) :
    ∃ n, Types.Declaration s n ∧ MethodIdentity n p := by
  simp only [Linked.read,procedure,pending,pure_bind,if_true] at ok
  obtain ⟨_,_,ok⟩ := bind_iff.mp ok
  obtain ⟨src,read,ok⟩ := bind_iff.mp ok
  obtain ⟨n,contract⟩ := Resolved.read_iff.mp (Linked.problem_iff.mp read)
  cases ok
  refine ⟨n,Types.declaredProc_iff.mp contract.declaration,?_⟩
  simp only [MethodIdentity,Vive.Frontend.decorate]
  rw [contract.result]
  simp

theorem method_published (run : declarations ms = .ok out) (unit : m ∈ ms) (row : d ∈ m.declarations.toList)
    (name : MethodToken d.header.words s) : ∃ p ∈ out.program.procs, ∃ n, Types.Declaration s n ∧ MethodIdentity n p := by
  obtain ⟨_,_,_,step,plan⟩ := Linked.declarations_iff.mp run
  obtain ⟨next,hit,same⟩ := (Layouts.resolve step).target unit
  obtain ⟨after,member,exact_⟩ := same.decls.target row
  rw [←exact_.header] at name
  obtain ⟨sig,ok⟩ := selects name (next.file.getD "")
  obtain ⟨f,group,_,exp,emit⟩ := plan.each hit member ok
  have singleton : group = [pending (next.file.getD "") after s sig] := (Except.ok.inj exp).symm
  rw [singleton] at emit
  obtain ⟨p,worker,read⟩ := emit _ (.head _)
  exact ⟨p,worker,typed read⟩

end ViveProofs.CoreSyntax.Ebnf
