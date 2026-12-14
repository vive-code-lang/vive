-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Plan.Frames

namespace Vive.Core.Reference.Library.WordMap.Disjoint.Plan
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]
private abbrev inv := (scheme K).invariant

private theorem examine (x : Cursor K) :
    ∃ y : Sigma (Group K), inv.policy y=x.r.policy ∧ inv.result y=answer x ∧
      inv.state y=(outer .positions (reg .i)).eval (env x 0) ∧ inv.potential y=x.work+1 := by
  by_cases h : x.more
  · exact ⟨⟨.lookup _,x,h,rfl⟩,rfl,rfl,rfl,rfl⟩
  · have end_ : x.i=x.r.n := Nat.le_antisymm x.bound (Nat.le_of_not_gt h)
    exact ⟨⟨.done,x,end_⟩,rfl,rfl,rfl,rfl⟩

private theorem compare (x : Cursor K) (ok : x.here) (le : x.j≤x.i) :
    ∃ y : Sigma (Group K), inv.policy y=x.r.policy ∧ inv.result y=answer x ∧
      inv.state y=(inner (reg .j)).eval (env x 0) ∧ inv.potential y=x.later+(x.i-x.j)+2 := by
  by_cases h : x.j=x.i
  · exact ⟨⟨.write,x,ok,h⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨⟨.scan _,x,ok,by omega,rfl⟩,rfl,rfl,rfl,rfl⟩

private theorem forward (x : Cursor K) (lt : x.more) (ok : x.r.fresh x.i) (s : Slots) :
    ∃ y : Sigma (Group K), inv.policy y=x.r.policy ∧ inv.result y=answer x ∧
      inv.state y=(outer .recorded (reg .next)).eval ((env x 0).withSaved s) ∧ inv.potential y=x.later+1 := by
  obtain ⟨y,p,r,f,n⟩ := examine (x.next lt s)
  refine ⟨y,p,?_,?_,n⟩
  · rw [r];unfold answer;rw [x.branch lt,if_pos ok];rfl
  · rw [f];simp only [Flow.Site.eval,outer,Env.slots,List.map_toArray,List.map_cons,List.map_nil];rfl

theorem sound : (scheme K).soundFor true := by
  intro k g s
  let x := g.val
  have h : x.matches_ k := g.property
  change inv.progress ⟨k,g⟩ (units k x) ((target k).destination true (world K k g) s)
  cases k with
  | start =>
    obtain ⟨y,p,r,f,n⟩ := examine {x with saved:=s}
    refine ⟨y,p,r,?_,?_⟩
    · rw [f];change _=(outer .positions zero).eval ((env x 0).withSaved s)
      simp only [Flow.Site.eval,outer,Env.slots,List.map_toArray,List.map_cons,List.map_nil,env]
      simp only [Env.withSaved,Env.value,Env.number,reg,obj,zero,show x.i=0 from h];rfl
    · rw [n];change 1+(x.work+1)≤x.work+2;omega
  | done =>
    have stop : x.stop=x.i := by simp [Cursor.stop,show x.i=x.r.n from h,Disjoint.Input.stop]
    refine ⟨?_,by change 1≤x.work+1;omega⟩
    change answer x=⟨true,x.args x.i,x.mem⟩
    simp only [answer,stop,show x.i=x.r.n from h,beq_self_eq_true]
  | lookup b =>
    have spend := x.spend h.1
    cases b
    · have ok : x.r.fresh x.i := by simp [Disjoint.Input.fresh,h.2]
      obtain ⟨y,p,r,f,n⟩ := forward x h.1 ok s
      refine ⟨y,p,r,f,?_⟩
      rw [n];change x.call.work+1+(x.later+1)≤x.work+1;omega
    · let a := x.check 0 s
      have ok : a.here := ⟨h.1,h.2,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
      obtain ⟨y,p,r,f,n⟩ := compare a ok (Nat.zero_le _)
      refine ⟨y,p,r,?_,?_⟩
      · rw [f];change _=(inner zero).eval ((env x x.call.work).withSaved s)
        simp only [Flow.Site.eval,inner,Env.slots,List.map_toArray,List.map_cons,List.map_nil];rfl
      · rw [n];change x.call.work+1+(x.later+(x.i-0)+2)≤x.work+1;omega
  | write =>
    obtain ⟨y,p,r,f,n⟩ := forward x h.1.1 (x.complete h) s
    refine ⟨y,p,r,f,?_⟩;rw [n];change 1+(x.later+1)≤x.later+(x.i-x.j)+2;omega
  | scan b =>
    cases b
    · obtain ⟨y,p,r,f,n⟩ := compare (x.check (x.j+1) s) (x.proceed h s) h.2.1
      refine ⟨y,p,r,?_,?_⟩
      · rw [f];change _=(inner (reg .checked)).eval ((env x 0).withSaved s)
        simp only [Flow.Site.eval,inner,Env.slots,List.map_toArray,List.map_cons,List.map_nil];rfl
      · rw [n];have lt : x.j<x.i := h.2.1
        change 1+(x.later+(x.i-(x.j+1))+2)≤x.later+(x.i-x.j)+2;omega
    · have lt : x.i<x.r.n := h.1.1
      refine ⟨?_,by change 1≤x.later+(x.i-x.j)+2;omega⟩
      change answer x=⟨false,x.args x.i,x.mem⟩
      simp only [answer,x.conflict h,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt)]
end Vive.Core.Reference.Library.WordMap.Disjoint.Plan
