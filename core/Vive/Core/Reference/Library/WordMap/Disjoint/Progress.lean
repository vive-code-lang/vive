-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Frames

namespace Vive.Core.Reference.Library.WordMap.Disjoint
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]
private abbrev inv := (scheme K).invariant

private theorem examine (x : Cursor K) (accepted : x.outcome=.accepted) (bound : x.i≤x.r.n) :
    ∃ y : Sigma (Group K), inv.policy y=x.r.policy ∧ inv.result y=answer x ∧
      inv.state y=(loop false (reg .i)).eval (env x 0) ∧ inv.potential y=x.r.n-x.i+1 := by
  by_cases h : x.i<x.r.n
  · exact ⟨⟨.visit _,x,accepted,h,rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨⟨.done,x,accepted,by omega⟩,rfl,rfl,rfl,rfl⟩

theorem sound : (scheme K).soundFor true := by
  intro k g s
  let x:=g.val
  have h : x.matches_ k := g.property
  change inv.progress ⟨k,g⟩ (units k x) ((target k).destination true (world K k g) s)
  cases k with
  | start o =>
    cases o
    case accepted =>
      obtain ⟨y,p,r,f,n⟩ := examine {x with saved:=s} h.2 (by change x.i≤x.r.n;rw [h.1];omega)
      refine ⟨y,p,r,?_,?_⟩
      · rw [f];change _=(loop false (.word (.lit 0))).eval ((env x x.work).withSaved s)
        simp only [Flow.Site.eval,loop,Env.slots,List.map_toArray,List.map_cons,List.map_nil,env]
        simp only [fields,Env.structured,Payload.value,Env.withSaved,Env.value,Env.number,reg,obj,Cursor.current,h.1,Bool.false_eq_true,↓reduceIte];rfl
      · rw [n];change x.work+1+(x.r.n-x.i+1)≤x.work+x.r.n+2;omega
    all_goals
      refine ⟨?_,by change x.work+1≤x.work+x.r.n+2;omega⟩
      change answer x=⟨false,x.args,x.memory x.outcome⟩
      simp only [answer,Request.result,h.2];rfl
  | done =>
    refine ⟨?_,by change 1≤x.r.n-x.i+1;omega⟩
    have t : (env x 0).object held=x.current.held := by
      unfold MapDisjoint.Batch.held MapDisjoint.Batch.mapOwner Cursor.current
      rw [(x.r.layout x.i).1,(x.r.layout x.i).2.2.2];rfl
    change answer x=⟨true,#[none,some x.r.view,some ((env x 0).object held),some x.current.resultStore],x.memory x.outcome⟩
    rw [t]
    simp only [answer,Request.result,h.1,Cursor.current,h.2];rfl
  | visit b =>
    let t := {x with i:=x.i+1,saved:=s}
    have lt : x.i<x.r.n := h.2.1
    obtain ⟨y,p,r,f,n⟩ := examine t h.1 lt
    refine ⟨y,p,r,?_,?_⟩
    · rw [f];change _=(loop b (reg .next)).eval ((env x 0).withSaved s)
      have move : t.current=(if b then x.moved else x.current) := by
        change x.r.split (x.i+1)=_
        rw [Input.split,h.2.2];rfl
      cases b <;>
        simp only [Flow.Site.eval,loop,Env.slots,List.map_toArray,List.map_cons,List.map_nil,
           Env.value,Env.number,reg,obj,env,fields,Env.structured,Payload.value,move,Bool.false_eq_true,↓reduceIte] <;> rfl
    · rw [n];change 1+(x.r.n-(x.i+1)+1)≤x.r.n-x.i+1;omega
end Vive.Core.Reference.Library.WordMap.Disjoint
