-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Projection.Effect
import ViveProofs.Renderer.Low.Storage
import ViveProofs.Renderer.Views.Group.Scalars

/-! Apply word-demand at an individual C label. Every parsed
    right-hand side uses the actual widths of its input cells.
    Only its destination width determines the retained result. -/
namespace ViveProofs.Renderer.Views.Projection
open Vive Core Native Reference
open C.Views (Vars)
open ViewC.Projection
open WordDemand (narrow project projectCell stored)
variable {s : Reference.Slots} {c : C.Views.Slots} {m : Memory} {vars : Vars}

open ViewC.Group (ScalarRule Accurate StagedPath)

theorem scalar (correct : Accurate rows p policy q start) (typed : Core.Typing.WellTyped p root notes)
    (here : Typed.Active p root notes policy q start pc s)
    (site : q.code[pc]? = some (.step op yes no)) (state : Storage vars.length m (represented vars s) c locs) [Named locs vars]
    (layout : Descriptors vars (represented vars s)) (norm : C.Views.Normalized vars c) (rule : ScalarRule true rows q pc vars (.step op yes no) b)
    (history : StagedPath p policy q start pc s) (ran : runOp policy s m op = .ok effect)
    (pref : runOp policy (represented vars s) m op = .ok alt) (same : display vars alt = display vars effect) :
    Follows b vars m c yes no (display vars effect) locs := by
  cases rule with
  | known plan valid =>
    obtain ⟨x,left,rest⟩ := Result.bind_ok ran
    obtain ⟨y,right,e⟩ := Result.bind_ok rest
    cases e
    have edge := Group.decidedWith correct history valid left right
    exact ⟨c,by simp [C.Views.Block.eval,display,edge],state,.refl⟩
  | @compared cmp x y e yes no rule =>
    rw [←same]
    obtain ⟨a,left,rest⟩ := Result.bind_ok pref
    obtain ⟨b,right,eq⟩ := Result.bind_ok rest
    cases eq
    apply finish _ norm
    refine ⟨_,?_,state,.refl⟩
    simp [C.Views.Block.eval,Group.compare_values state norm rule left right]
    cases cmp.eval a b <;> rfl
  | measured _ bind_ value_ =>
    rw [←same]
    obtain ⟨x,read,e⟩ := Result.bind_ok pref
    cases e
    simpa only [display,write] using Group.assignedAs state bind_ (integer (state.extent read layout value_))
  | copied plan perm bind_ value_ =>
    rw [←same]
    obtain ⟨x,read,e⟩ := Result.bind_ok pref
    cases e
    obtain ⟨_,term,_⟩ := Group.present state norm value_ read
    simpa only [display,write] using Group.assignedAs state bind_ (Group.converted term)
  | @moved yes dst target src val no plan perm bind_ value_ ty =>
    rw [←same]
    obtain ⟨x,read⟩ := readWordUse typed here site (role := .take) (by operand_facts at ⊢) rfl ty
    have chosen := WordDemand.project_read (mask vars) read
    change readArg (represented vars s) _ = _ at chosen
    obtain ⟨v,live,eq⟩ := Result.bind_ok chosen
    cases v <;> cases eq
    simp only [runOp,live,bind,Except.bind,pure,Except.pure] at pref
    cases pref
    obtain ⟨_,term,_⟩ := Group.present state norm value_ chosen
    simp only [display,represented,WordDemand.project_set,WordDemand.project_twice]
    simpa [projectCell,represented] using
      Group.assignedAs (state.clear src) bind_ (Group.converted term)
  | assigned w plan permits expr bind_ =>
    rw [←same]
    obtain ⟨dst,form,rfl⟩ := w
    have all : Words.Readable (represented vars s) form := by
      intro arg mem
      obtain ⟨v,hit⟩ := Group.formulaReadable typed here form site arg mem
      exact ⟨_,WordDemand.project_read _ hit⟩
    obtain ⟨_,got⟩ := Words.formula_reads_of all
    obtain ⟨v,read,eq⟩ := Group.computed state norm (Low.bounded history.toRaw) expr got
    rw [Words.formula_run got] at pref
    cases pref
    simpa only [display,write,eq] using Group.assignedAs state bind_ read

end ViveProofs.Renderer.Views.Projection
