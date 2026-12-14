-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Primitives

/-! Connect an interpreted invocation to its record in the lexical
    program, including the authored operands and selected target. -/
namespace Vive.Compiler.Correspondence.Framed
open Operation (supplied invoke issueEditor issuePair issueRepeat performIn)

/-- Each successful call binding records the original callee token,
    the symbol selected in its scope, the supplied arguments (including
    the receiver) and the exact expansion of positional forwarding. -/
theorem Callee.recorded {callee : Callee} {value : List String}
    (run : ((callee.bind given dest expected edge).run ctx).run start = .ok (value,done)) :
    ∃ site ∈ done.program.calls.toList, site.target = callee.written ∧
      (∃ args frame prepared, ((callee.prepare given dest expected edge).run ctx).run start = .ok ((args,frame),prepared) ∧
        site.arguments = args.val ∧ site.symbol = frame.signature.applied (callee.symbol ctx)) ∧
      site.arguments.formals = callee.signature.inputs ∧ site.success.names = callee.signature.successResults.map (·.name) ∧
      CallOutputs.roles site.failure? = failureRoles callee.signature site.success dest.isSome ∧
      site.success.results = value ∧
      (callee.formals given).map (List.map Input.term) = .ok site.arguments.inferred ∧
      Forward argumentName ((callee.supplied given).map Input.term) site.arguments.inferred site.arguments.authored := by
  obtain ⟨⟨⟨arg,frame⟩,prepared⟩,origin,rest⟩ := Core.Result.bind_ok run
  obtain ⟨⟨⟨span,refused⟩,invoked⟩,_,rest⟩ := Core.Result.bind_ok rest
  obtain ⟨⟨results,accepted⟩,_,eq⟩ := Core.Result.bind_ok rest
  dsimp only at eq
  split at eq
  case isFalse => contradiction
  rename_i shape
  let plan := InvocationPlan.mk callee.written (frame.signature.applied (callee.symbol ctx)) (callee.workerSignature ctx frame.signature.frame)
    arg.val results refused span.1 span.2
  have record : done.program.calls = accepted.program.calls.push plan := by
    exact congrArg (fun p => p.2.program.calls) (Except.ok.inj eq).symm
  refine ⟨plan,by simp [record],rfl,⟨arg,frame,prepared,origin,rfl,rfl⟩,arg.property.2.2,shape.1,shape.2,?_,arg.property.2.1,?_⟩
  · exact congrArg Prod.fst (Except.ok.inj eq)
  rw [←arg.property.1]
  exact arg.val.forwarded

private theorem perform_run :
    (perform site op edge).run ctx = (performIn ctx site op edge).run ctx := by
  simp only [perform, ReaderT.run_bind, show (read : Read Context).run ctx = pure ctx by rfl, pure_bind]

theorem editor_recorded {op : Operation} {ctx : Context}
    (primitive : op.invokes = false) (target : op.target = "edit.call")
    (run : ((perform site op edge).run ctx).run s = .ok ((),done)) :
    ∃ p ∈ done.program.editors.toList, p.site = site ∧ p.op = op ∧ op.handler ctx p.handler = .ok p.target := by
  rw [perform_run] at run
  unfold performIn at run
  simp only [primitive,target,Bool.false_eq_true,↓reduceIte,bind_pure] at run
  change ((issueEditor ctx site op edge).run ctx).run s = .ok ((),done) at run
  obtain ⟨⟨⟨plan,_⟩,_⟩,_,more⟩ := Core.Result.bind_ok run
  obtain ⟨_,_,pending⟩ := Core.Result.bind_ok more
  obtain ⟨⟨key,_⟩,_,issue⟩ := Core.Result.bind_ok pending
  obtain ⟨_,_,last⟩ := Core.Result.bind_ok issue
  cases last
  exact ⟨{plan.val with key},by simp,plan.property⟩

theorem pair_recorded {op : Operation} {ctx : Context}
    (primitive : op.invokes = false) (target : op.target = PairCall.form splitAt)
    (run : ((perform site op edge).run ctx).run s = .ok ((),done)) :
    ∃ p ∈ done.program.pairs.toList, p.mode = PairCall.pair splitAt ∧ p.call.site = site ∧
      p.call.op = op ∧ op.handler ctx p.call.handler = .ok p.call.target := by
  rw [perform_run] at run
  have use_ : ((issuePair splitAt ctx site op edge).run ctx).run s = .ok ((),done) := by
    unfold performIn at run
    simp only [primitive,target,Bool.false_eq_true,↓reduceIte,bind_pure] at run
    cases splitAt <;> simpa [PairCall.form] using run
  obtain ⟨⟨⟨plan,_⟩,_⟩,_,more⟩ := Core.Result.bind_ok use_
  obtain ⟨_,_,pending⟩ := Core.Result.bind_ok more
  obtain ⟨⟨key,_⟩,_,issue⟩ := Core.Result.bind_ok pending
  obtain ⟨_,_,last⟩ := Core.Result.bind_ok issue
  cases last
  exact ⟨⟨{plan.val with key},PairCall.pair splitAt⟩,by simp,rfl,plan.property⟩

theorem repeat_recorded {op : Operation} {ctx : Context}
    (primitive : op.invokes = false) (target : op.target = "buffer.repeat")
    (run : ((perform site op edge).run ctx).run s = .ok ((),done)) :
    ∃ p ∈ done.program.repeats.toList, p.site = site ∧ p.op = op ∧ p.scope = s.scope.names := by
  rw [perform_run] at run
  unfold performIn at run
  simp only [primitive,target,Bool.false_eq_true,↓reduceIte,bind_pure] at run
  simp only [if_neg (by decide : "buffer.repeat" ≠ "edit.call")] at run
  change ((issueRepeat site s.scope.names op edge).run ctx).run s = .ok ((),done) at run
  unfold issueRepeat at run
  split at run
  · rename_i dst n seed eq
    obtain ⟨_,_,pending⟩ := Core.Result.bind_ok run
    obtain ⟨⟨start,_⟩,_,more⟩ := Core.Result.bind_ok pending
    obtain ⟨_,_,last⟩ := Core.Result.bind_ok more
    cases last
    refine ⟨⟨site,op,s.scope.names,dst,n,seed,eq,start⟩,?_,rfl,rfl,rfl⟩
    simp
  · contradiction

private theorem supplied_window {op : Operation} {given : Option (Written op)}
    (source : op.windows? = some terms) (read_ : ((supplied op fs).run ctx).run s = .ok ((args,given),t)) :
    ∃ w, given = some w := by
  unfold supplied at read_
  split at read_
  · obtain ⟨⟨_,_⟩,_,eq⟩ := Core.Result.bind_ok read_
    cases eq
    exact ⟨_,rfl⟩
  · rename_i fail
    rw [source] at fail
    cases fail

private theorem actuals_window {op : Operation} {row : Actuals op}
    (source : op.windows? = some terms)
    (read_ : ((actuals site op target).run ctx).run s = .ok (row,t)) : ∃ w, row.windows? = some w := by
  unfold actuals at read_
  obtain ⟨⟨sig,t'⟩,_,next⟩ := Core.Result.bind_ok read_
  obtain ⟨⟨⟨args,w⟩,state⟩,origin,after_⟩ := Core.Result.bind_ok next
  obtain ⟨v,rfl⟩ := supplied_window source origin
  obtain ⟨_,_,eq⟩ := Core.Result.bind_ok after_
  cases eq
  exact ⟨v,rfl⟩

private theorem invoke_window {op : Operation}
    (source : op.windows? = some terms)
    (read_ : ((invoke site op target edge).run ctx).run s = .ok ((),done)) :
    ∃ p ∈ done.program.windows.toList, p.operation = op ∧ p.target = target ∧ p.args.written = terms := by
  obtain ⟨⟨args,_⟩,origin,rest⟩ := Core.Result.bind_ok read_
  obtain ⟨w,got⟩ := actuals_window source origin
  obtain ⟨⟨_,state⟩,_,choice⟩ := Core.Result.bind_ok rest
  simp only [got] at choice
  obtain ⟨⟨a,_⟩,_,more⟩ := Core.Result.bind_ok choice
  obtain ⟨_,_,more⟩ := Core.Result.bind_ok more
  obtain ⟨⟨b,_⟩,_,last⟩ := Core.Result.bind_ok more
  cases last
  refine ⟨⟨op,target,state.scope.names,w.val,w.property,a,b⟩,?_,rfl,rfl,Option.some.inj (w.property.symm.trans source)⟩
  simp

/-- An explicit invocation records its parsed window expressions. -/
theorem window_recorded {op : Operation} {ctx : Context}
    (source : op.windows? = some terms)
    (explicit : op.invokes = true)
    (read_ : ((perform site op edge).run ctx).run s = .ok ((),done)) :
    ∃ p ∈ done.program.windows.toList, p.operation = op ∧ ctx.targetAt op.callee = .ok p.target ∧ p.args.written = terms := by
  rw [perform_run] at read_
  unfold performIn at read_
  simp only [explicit,↓reduceIte,bind_pure] at read_
  cases hit : ctx.targetAt op.callee with
  | error msg => rw [hit] at read_; contradiction
  | ok target =>
    rw [hit] at read_
    obtain ⟨p,member,op_,rfl,args⟩ := invoke_window source read_
    exact ⟨p,member,op_,rfl,args⟩

end Vive.Compiler.Correspondence.Framed
