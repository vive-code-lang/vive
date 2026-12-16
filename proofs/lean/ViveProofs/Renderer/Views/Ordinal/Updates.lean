-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ordinal.Numbers
import Vive.Core.Optimize.Elision.Walk

/-! The source instruction supplies exact words for the tracked
    affine assignments. All other updates use the existing checked
    frame rules to retain only unaffected observations. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Optimizer.Elision (values Variable Form)

inductive Produced (s : Slots) : Change → UInt64 → Prop where
  | assign (get : readArg s a = .ok x) : Produced s (.assign a) x
  | add (u : readArg s a = .ok x) (v : readArg s b = .ok y) : Produced s (.add a b) (x+y)
  | sub (u : readArg s a = .ok x) (v : readArg s b = .ok y) : Produced s (.sub a b) (x-y)
  | scale (get : readArg s a = .ok x) : Produced s (.scale a n) (n*x)

theorem Produced.evaluates (g : Produced s expr val) (f : Describes row start lap s) (computed : expr.apply row = some x) :
    Same val.toNat (number x start lap) := by
  cases g with
  | assign get => exact f.read computed get
  | scale get =>
    obtain ⟨a,read,done⟩ := Option.bind_eq_some.mp computed
    cases done
    simpa [Lane.scale] using (f.read read get).scale _
  | add u v =>
    obtain ⟨a,left,more⟩ := Option.bind_eq_some.mp computed
    obtain ⟨b,right,done⟩ := Option.bind_eq_some.mp more
    cases done
    simpa using (f.addend left u).add (f.addend right v)
  | sub u v =>
    obtain ⟨a,left,more⟩ := Option.bind_eq_some.mp computed
    obtain ⟨b,right,done⟩ := Option.bind_eq_some.mp more
    cases done
    simpa [Int.sub_eq_add_neg] using (f.addend left u).sub (f.addend right v)

private theorem produced (raw : runOp policy s m op = .ok out) (choose : update op = some (i,expr)) (small : i < s.size) :
    ∃ v : UInt64, values out.slots (.word i) = v.toNat ∧ Produced s expr v := by
  unfold update at choose
  split at choose <;> cases choose
  · obtain ⟨v,get,done⟩ := Result.bind_ok raw
    cases done
    exact ⟨v,Optimizer.Elision.assigned small v,.assign get⟩
  all_goals
    obtain ⟨x,left,more⟩ := Result.bind_ok raw
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
  · exact ⟨_,Optimizer.Elision.assigned small _,.add left right⟩
  · exact ⟨_,Optimizer.Elision.assigned small _,.sub left right⟩
  · refine ⟨x*y,Optimizer.Elision.assigned small _,?_⟩
    rw [UInt64.mul_comm]
    cases right
    exact .scale left
  · cases left
    exact ⟨_,Optimizer.Elision.assigned small _,.scale right⟩
  · refine ⟨x <<< (y % 64),Optimizer.Elision.assigned small _,?_⟩
    rw [shift]
    cases right
    exact .scale left

def Took (t : Test) (s : Slots) :=
  ∃ x y, readArg s t.left = .ok x ∧ readArg s t.right = .ok y ∧ t.relation.holds x.toNat y.toNat

theorem Took.flipped (t : Took test_ s) : Took test_.flip s := by
  obtain ⟨x,y,a,b,ok⟩ := t
  exact ⟨y,x,b,a,IR.WordRelation.flip_sound ok⟩

private theorem compared (raw : runOp policy s m op = .ok out) (hit : compare_ out.ok op = some e) : Took e s := by
  unfold compare_ at hit
  split at hit <;> cases hit
  obtain ⟨x,left,more⟩ := Result.bind_ok raw
  obtain ⟨y,right,done⟩ := Result.bind_ok more
  cases done
  exact ⟨x,y,left,right,IR.Cmp.edge_sound ..⟩

structure Executed (e : Edge) (s t : Slots) : Prop where
  frame : ∀ writes, e.writes = some writes → ∀ v : Variable, v.slot ∉ writes → values t v = values s v
  assigned : ∀ i expr, e.assign = some (i,expr) → ∃ v : UInt64, values t (.word i) = v.toNat ∧ Produced s expr v
  compared : ∀ c, e.test = some c → Took c s

private theorem operation (raw : runOp policy s m op = .ok out) (width : len ≤ s.size) :
    Executed (Edge.ofOp len op out.ok) s out.slots := by
  refine ⟨(Optimizer.Elision.Edge.op (inputs:=.opaque) raw width).1,?_,fun _ q => compared raw q⟩
  intro i w found
  obtain ⟨enabled,inside⟩ := Option.filter_eq_some.mp found
  exact produced raw enabled (Nat.lt_of_lt_of_le (of_decide_eq_true inside) width)

private theorem silent {op : Op} (edge : (Optimizer.Elision.Edge.ofOp len .opaque op ok).applies s t)
    (u : update op = none) (c : compare_ ok op = none) : Executed (Edge.ofOp len op ok) s t :=
  ⟨edge.1,by simp [Edge.ofOp,u],by simp [Edge.ofOp,c]⟩

private theorem at_step {b : Bool} :
    (if b then yes else no, Edge.ofOp len op b) ∈ edges len (.step op yes no) := by
  cases b <;> simp [edges]

theorem crossed (step : RawStep q policy pc s dst t) (shape : q.decl.slots.length ≤ s.size) :
    ∃ ins e, q.code[pc]? = some ins ∧ (dst,e) ∈ edges q.decl.slots.length ins ∧ Executed e s t := by
  cases step with
  | jump code => exact ⟨_,_,code,List.mem_cons_self,fun _ _ _ _ => rfl,by simp,by simp⟩
  | op code raw => exact ⟨_,_,code,at_step,operation raw shape⟩
  | denied site why =>
    refine ⟨_,_,site,at_step (b:=false),silent (Optimizer.Elision.Edge.denied why) ?_ ?_⟩ <;> cases why <;> rfl
  | scheduled site event =>
    refine ⟨_,_,site,at_step,silent (Optimizer.Elision.Edge.scheduled event) ?_ ?_⟩ <;> cases event <;> rfl
  | windowRefused code =>
    exact ⟨_,_,code,at_step (b:=false),fun _ _ _ _ => rfl,by simp [Edge.ofOp,update],by simp [Edge.ofOp,compare_]⟩
  | call code _ _ => exact ⟨_,_,code,at_step,silent Optimizer.Elision.opaque_call rfl rfl⟩

theorem Executed.follows (e : Executed edge s t) (row : Describes fields start lap s)
    (hit : edge.result fields v = some x) : Same (values t v) (number x start lap) := by
  have kept (seen : Edge.result.kept edge fields v = some x) : Same (values t v) (number x start lap) := by
    unfold Edge.result.kept at seen
    split at seen <;> try contradiction
    rename_i ok
    cases w : edge.writes with
    | none => simp [w] at ok
    | some xs =>
      rw [e.frame xs w v (by simpa [w] using ok)]
      exact row.at_ seen
  unfold Edge.result at hit
  split at hit
  · rename_i i expr set_
    split at hit
    · subst v
      obtain ⟨v,eq,run_⟩ := e.assigned i expr set_
      rw [eq]
      exact run_.evaluates row hit
    · exact kept hit
  · exact kept hit

end ViveProofs.Renderer.Views.Ordinal
