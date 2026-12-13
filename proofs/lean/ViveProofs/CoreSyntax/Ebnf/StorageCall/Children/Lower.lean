-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Children.Request

/-! The exclusive-slice lowering selects the internal worker
    of the resolved target, with a different receiver layout
    when the parent is itself a child descriptor. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Line ProcedureScope Record nameArg)
open Vive.Core.ExclusiveSlices (Child Names EditTargets children editOwner lowerLine)
namespace Children
open Vive.Core.Result (bind_ok)

private theorem mapped {scope : ProcedureScope} {d : Proc} {line : Line} {r : Request}
    (select : nameArg r.target = .ok (name,args)) (hit : scope.resolveAt d.layoutSite line.issuedIn name = .ok callee)
    (eq : line.words = r.words) :
    (lowerLine records scope ids edits n d spans line).toOption =
      (r.choose records d callee ids edits spans).map (fun t => r.line n line t.1 t.2) := by
  rcases r with ⟨target,parent,mode,rest⟩
  dsimp only at select
  cases mode <;>
    simp [lowerLine,lowerLine.lowerCall,eq,Request.words,Access.op,Access.bounds,select,hit,bind,Except.bind,
      Request.choose,Request.borrow,Request.edit,Request.receiver]
  case edit ix =>
    cases got : edits[(callee.name,editOwner records d parent)]? with
    | none => rfl
    | some worker =>
      by_cases own : editOwner records d parent != .child
      · simp only [own,↓reduceIte]; rfl
      · simp only [if_neg own,lowerLine.get]
        cases spans.find? (·.name == parent) <;> rfl
  all_goals
    cases id_ : ids[callee.name]? with
    | none => rfl
    | some worker =>
      simp only [Option.bind_some]
      generalize children callee = cs
      rcases cs with _|⟨x,_|⟨y,_|⟨z,tail⟩⟩⟩ <;> try rfl
      all_goals
        cases got : spans.find? (·.name == parent) <;>
          simp [pure,Except.pure,got,Request.line,Request.place,Access.bounds,Request.worker,Access.suffix,String.append_assoc,guard] <;> rfl

private theorem arrived {scope : ProcedureScope} {d : Proc} {line : Line} {r : Request}
    (select : nameArg r.target = .ok (name,args)) (hit : scope.resolveAt d.layoutSite line.issuedIn name = .ok callee)
    (eq : line.words = r.words) :
    lowerLine records scope ids edits n d spans line = .ok out ↔
      ∃ worker c, r.choose records d callee ids edits spans = some (worker,c) ∧ out = r.line n line worker c := by
  have z := mapped (records:=records) (ids:=ids) (edits:=edits) (spans:=spans) (n:=n) select hit eq
  have lift {s : Except String Line} : s = .ok out ↔ s.toOption = some out := by cases s <;> simp [Except.toOption]
  rw [lift,z]
  cases r.choose records d callee ids edits spans with
  | none => simp
  | some x =>
    cases x
    simp [eq_comm (a:=out),and_assoc]

theorem lower_iff (shape : (line : Line).words = (r : Request).words) :
    lowerLine records scope ids edits n d spans line = .ok out ↔ Result records scope ids edits n d spans line r out := by
  constructor
  · intro ok
    have target : ∃ callee, Chosen scope d line r.target callee := by
      rcases r with ⟨target,parent,access,rest⟩
      cases access <;>
        simp only [lowerLine,shape,Request.words,Access.op,Access.bounds,List.cons_append,List.nil_append,
          lowerLine.lowerCall,pure_bind] at ok
      all_goals
        obtain ⟨⟨name,args⟩,read,more⟩ := bind_ok ok
        obtain ⟨callee,hit,_⟩ := bind_ok more
        exact ⟨callee,name,args,Types.nameArgs_iff.mp read,hit⟩
    obtain ⟨callee,name,args,read,hit⟩ := target
    obtain ⟨worker,c,chosen,out_⟩ := (arrived (Types.nameArgs_iff.mpr read) hit shape).mp ok
    exact ⟨callee,worker,c,⟨name,args,read,hit⟩,chosen,out_⟩
  · rintro ⟨callee,worker,c,⟨name,args,parse_,hit⟩,pick,eq⟩
    exact (arrived (Types.nameArgs_iff.mpr parse_) hit shape).mpr ⟨worker,c,pick,eq⟩

end Children

end ViveProofs.CoreSyntax.Ebnf.StorageCall
