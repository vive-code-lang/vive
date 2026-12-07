-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Frames

/-! Recover the declaration used to check the body from the public
    declaration of the allocated procedure. The labels have already
    become PCs. Literal pooling assigns final region numbers. -/
namespace Vive.Core.Admission

open Check Result

def frameDecl (d : Proc) := {beforePromising d with labels := []}

private theorem rename_unpool (s : Slot) (n : String) :
    unpool {s with name := n} = {unpool s with name := n} := by
  unfold unpool
  cases b : s.byteLiteral
  · rw [show ({s with name := n} : Slot).byteLiteral = none from b]
  · rename_i v
    rw [show ({s with name := n} : Slot).byteLiteral = some v from b]

@[simp] theorem unpool_name (s : Slot) : (unpool s).name = s.name := by
  unfold unpool
  split <;> rfl

theorem bodyScope_before (d : Proc) :
    beforePromising (ValueInputs.bodyScope d) = ValueInputs.bodyScope (beforePromising d) := by
  unfold beforePromising ValueInputs.bodyScope
  split <;> try rfl
  simp only [pure_bind,pure,bind,Id.run,beforePromising,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [unpool_name]
  split <;> simp [rename_unpool]

private def schema (d : Proc) := {d with body := #[],labels := []}

private theorem placed_schema : schema (PlaceOperands.lower plan scope d code).1 = schema d := by
  unfold PlaceOperands.lower
  split <;> rfl

private theorem live_schema : schema (LoanLiveness.elaborate callees quiet d code).1 = schema d := by
  unfold LoanLiveness.elaborate
  split <;> rfl

private theorem bodyScope_schema (d : Proc) :
    schema (ValueInputs.bodyScope d) = ValueInputs.bodyScope (schema d) := by
  unfold schema ValueInputs.bodyScope
  split <;> rfl

private theorem resolve_schema (hit : resolveBody p scope methods d = .ok b)
    (impl : b.decl.nativeLeaf.isNone && !b.decl.isMethod) :
    schema (ValueInputs.bodyScope b.decl) = schema b.scope := by
  unfold resolveBody withOperands finishFrame at hit
  by_cases leaf : d.nativeLeaf.isSome || d.isMethod
  · simp only [if_pos leaf] at hit
    repeat' split at hit
    all_goals cases Except.ok.inj hit; simp at impl; simp [impl.1,impl.2] at leaf
  simp only [if_neg leaf,pure_bind] at hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨⟨_,_⟩,_,hit⟩ := bind_ok hit
  obtain ⟨prepared,_,hit⟩ := bind_ok hit
  obtain ⟨code,_,hit⟩ := bind_ok hit
  cases Except.ok.inj hit
  rw [bodyScope_schema,placed_schema,←bodyScope_schema]
  rfl

@[simp] theorem bodyScope_body (d : Proc) : (ValueInputs.bodyScope d).body = d.body := by
  unfold ValueInputs.bodyScope
  split <;> rfl

@[simp] theorem bodyScope_children (d : Proc) : (ValueInputs.bodyScope d).childWindows = d.childWindows := by
  unfold ValueInputs.bodyScope
  split <;> rfl

@[simp] theorem bodyScope_args (d : Proc) : (ValueInputs.bodyScope d).args.length = d.args.length := by
  unfold ValueInputs.bodyScope
  split
  · rfl
  exact List.length_map _

theorem frameDecl_names (d : Proc) :
    (frameDecl d).slots.map (·.name) = d.slots.map (·.name) := by
  simp only [Proc.slots,frameDecl,beforePromising,List.map_append,List.map_map,Function.comp_def,unpool_name]

private theorem candidate_schema (o : Origin) (b : Body) : schema (o.candidate b).decl = schema b.decl := by
  by_cases leaf : b.decl.nativeLeaf.isSome || b.decl.isMethod
  · simp only [Origin.candidate,Body.elaborate,if_pos leaf]
  simp only [Origin.candidate,Body.elaborate,if_neg leaf]
  exact live_schema

theorem Origin.Frame.visible {o : Origin} {b : Body} (frame : o.Frame q (o.candidate b))
    (resolve : resolveBody o.source o.scope o.raw.methods d = .ok b)
    (impl : q.decl.nativeLeaf.isNone && !q.decl.isMethod) :
    Admission.frameDecl (ValueInputs.bodyScope q.decl) = Admission.frameDecl (o.candidate b).input := by
  let f := fun d : Proc => d.nativeLeaf.isNone && !d.isMethod
  have real := congrArg f frame.decl
  change f q.decl = f (o.candidate b).decl at real
  have orig := congrArg f (candidate_schema o b)
  change f (o.candidate b).decl = f b.decl at orig
  change f q.decl at impl
  rw [real,orig] at impl
  have raw := resolve_schema resolve impl
  have c : schema (ValueInputs.bodyScope (o.candidate b).decl) = schema (o.candidate b).scope := by
    rw [bodyScope_schema,candidate_schema,←bodyScope_schema,raw]
    rfl
  have equal := congrArg (fun d => beforePromising {d with body := (o.candidate b).decl.body}) c
  have eq : {ValueInputs.bodyScope (o.candidate b).decl with body := (o.candidate b).decl.body} =
      ValueInputs.bodyScope (o.candidate b).decl := by rw [←bodyScope_body (o.candidate b).decl]
  unfold Admission.frameDecl
  rw [bodyScope_before,frame.decl,←bodyScope_before,←eq]
  exact equal

end Vive.Core.Admission
