-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Script
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Primitive

/-! A ledger update preserves every frame when the symbolic bindings
    and saved slots agree. The next segment runs with the updated memory. -/
namespace Vive.Core.Reference.Interleaving.Segments
open Library.Adapter (Env Payload)
open Scheduler (World)

theorem slots_eq {e f : Env W V} (word : e.scalar = f.scalar) (obj : e.object = f.object)
    (saved : e.saved = f.saved) : e.structured.slots = f.structured.slots := by
  have payload (v : Payload W V) : v.value e = v.value f := by
    refine Payload.rec (motive_1 := fun p => p.value e = p.value f)
      (motive_2 := fun xs => xs.values e = xs.values f) ?_ ?_ ?_ ?_ rfl ?_ v
    · intro n; cases n <;> simp [Payload.value,Env.number,word]
    · intro a; simp [Payload.value,obj]
    · intro p ih; simp [Payload.value,ih]
    · intro xs ih; simp [Payload.value,ih]
    · intro p xs h t; simp [Library.Adapter.Fields.values,h,t]
  have h : e.structured.value = f.structured.value := by
    funext v
    cases v with
    | vacant => rfl
    | saved _ => simp [Env.value,Env.structured,saved]
    | word w => cases w <;> simp [Env.value,Env.number,Env.structured,word]
    | object o => exact congrArg some (payload o)
  funext s; unfold Env.slots; rw [h]

theorem init_cell (e : Env W V) (slot : e.value v = some (.buffer 1 #[]))
    (yes : (Reference.request e.policy (e.memory 0) 1).1 = ok) (s : Library.Adapter.Template W V) :
    runOp e.policy (e.slots s) (e.memory 0) (.init i (.lit 1)) =
      .ok ⟨ok,e.slots (if ok then s.set! i v else s),(Reference.request e.policy (e.memory 0) 1).2⟩ := by
  simp only [runOp,readArg,bind,Except.bind,pure,Except.pure]
  change (let (allowed,mem) := Reference.request e.policy (e.memory 0) 1
    if !allowed then Except.ok (Effect.mk false (e.slots s) mem)
    else Except.ok ⟨true,(e.slots s).set! i (some (.buffer 1 #[])),mem⟩) = _
  cases h : Reference.request e.policy (e.memory 0) 1
  rw [h] at yes
  cases ok <;> simp_all [Env.put,-Array.set!_eq_setIfInBounds]

private theorem Cursor.retained {cur : Cursor p W V} (at_ : cur.at e a) (slots : f.slots = e.slots) : cur.at f a := by
  obtain ⟨banks,s,staged,rfl⟩ := at_
  refine ⟨banks,s,staged,?_⟩
  simp [Cursor.actual,Point.frame,Saved.frame,slots]

variable {d : Hosted.Driver σ} {h : σ} {p : Checked} {env : Library.Adapter.World I W V}
    {cur : Cursor p W V} {w : World} {x y : I} {admit : Nat → Scheduler.Activation → Bool}

theorem Segment.afterLocal (segment : Segment env (cur.goto (if ok then yes else no) out))
    (site : cur.code = some (.step op yes no)) (simple_ : simple op)
    (effect : runOp (env y).policy ((env x).slots cur.current.slots) w.memory op =
      .ok ⟨ok,(env x).slots out,(env y).memory 0⟩)
    (slots : (env y).slots = (env x).slots) (at_ : (Head.active cur).at (env x) task) (clk : Clock) (i : Nat) :
    ∃ next v, Hosted.run d p cfg (env y).policy task (w,h) (span clk i (segment.length+1)) admit = .ok (next,v,h) ∧
      segment.head.at (env y) next ∧ v.memory = (env y).memory 0 := by
  obtain ⟨a,rfl,own⟩ := at_
  have here := Cursor.instruction site own
  obtain ⟨banks,saved,kept,rfl⟩ := own
  obtain ⟨bs,step_⟩ := local_ (p := p) (cfg := cfg) here simple_ effect
  have turn := selected (d := d) (h := h) (permit := admit (clk i)) (simple_ordinary here simple_) step_
  have tail := segment.sound y _ (Cursor.retained ⟨bs,saved,kept,rfl⟩ slots)
  let v := {w with memory := (env y).memory 0}
  obtain ⟨next,final_,ran,m,done_⟩ := Delay.until (d := d) (cfg := cfg) (h := h) (admit := admit) (w := v) tail rfl clk (i+1)
  refine ⟨next,final_,?_,done_,m⟩
  simp only [span_more,Hosted.run,Hosted.step,Scheduler.visit,turn,bind,Except.bind]
  exact ran
end Vive.Core.Reference.Interleaving.Segments
