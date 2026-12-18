-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Bodies.Ordered.State
import ViveProofs.ABI.Mapped.Bodies.Retention

/-! Closed forms for each ordered write, in source order.
The private counters are separate from the affine cache cells. -/
namespace ViveProofs.ABI.Mapped.Bodies.Ordered
open Vive.Core Native.MappedC.Bodies Native.MappedC.Bodies.Ordered
open Vive.C.Mapped
open Body (Cells Vars Space Span Gate Region Iteration Updates Branch Block)

variable {ctx : Cursor} {s : Cells} {vs : Vars} {forms fs : Forms} {r : Region} {it : Iteration} {i : UInt64}

theorem writes (known : Known forms s i) (ok : written vs forms ops = some fs) :
    ∃ after_, Body.writes .specified vs s ops = some after_ ∧ Known fs after_ i := by
  induction ops generalizing forms s with
  | nil => cases ok; exact ⟨_,rfl,known⟩
  | cons op more ih =>
    obtain ⟨d,e⟩ := op
    obtain ⟨a,eq,tail⟩ := Option.bind_eq_some.mp ok
    obtain ⟨out,ran,valid⟩ := ih (known.record (d := d) (a := a)) tail
    have rhs := known.polynomial eq
    unfold Renderer.Workers.WordVal Renderer.Eval at rhs
    exact ⟨out,by simp [Body.writes,rhs,Renderer.intWord_nat,ran],valid⟩

private structure Separate (it : Iteration) (forms : Forms) : Prop where
  diff : it.laps ≠ it.lap
  lap : it.lap ∉ forms.map Prod.fst
  laps : it.laps ∉ forms.map Prod.fst
  initial : it.laps ∉ it.initial.map Prod.fst
  increment : it.lap ∉ it.advance.map Prod.fst
  limit : it.laps ∉ it.advance.map Prod.fst

private theorem separate (at_ : r.iteration = some it) (ok : privateCells r forms) : Separate it forms := by
  obtain ⟨pair,each,init,step⟩ := ok
  simp only [clock,initial,advances,at_,Option.elim_some] at *
  have a : it.lap ∈ [it.lap,it.laps] := by simp
  have b : it.laps ∈ [it.lap,it.laps] := by simp
  have distinct : it.lap ≠ it.laps := by simpa using pair
  exact ⟨distinct.symm,each _ a,each _ b,init _ b,step _ a,step _ b⟩

theorem ofCell (at_ : s v = some (.word i)) : Body.word s (.reg v) = some i := by
  simp [Body.word,Body.value,at_]

private theorem start (at_ : s v = some (.word i)) : Known [(v,.coordinate)] s i := by
  intro d a hit
  cases List.mem_singleton.mp hit
  simpa using at_

theorem seed_known (at_ : s r.gate.counter = some (.word ctx.i)) (zero : ctx.lap = 0)
    (plan : Legal vs row r forms) :
    ∃ after_, Body.seed .specified vs s ctx.laps r.iteration = some after_ ∧
      Clock r.iteration ctx after_ ∧ Known forms after_ ctx.i := by
  obtain ⟨_,_,_,_,_,ok,key,cells⟩ := plan
  cases h : r.iteration with
  | none =>
    simp [Native.MappedC.Bodies.Ordered.seed,initial,h,written] at ok
    subst forms
    exact ⟨s,rfl,by simp [Clock],start at_⟩
  | some it =>
    have sep := separate h cells
    have remain : it.laps ≠ r.gate.counter := fun eq => sep.laps (eq.symm ▸ List.mem_map.mpr ⟨_,key,rfl⟩)
    let lim := Body.put s it.laps (.word ctx.laps)
    have val : lim r.gate.counter = some (.word ctx.i) := (same remain.symm).trans at_
    simp only [Native.MappedC.Bodies.Ordered.seed,initial,h,Option.elim_some] at ok
    obtain ⟨after_,ran,known⟩ := writes (start val) ok
    have count : after_ it.laps = some (.word ctx.laps) :=
      (Body.writes_keeps _ sep.initial ran).trans (by simp [lim,Body.put])
    refine ⟨Body.put after_ it.lap (.word 0),?_,?_,known.preserve sep.lap⟩
    · rw [Body.seed,ran]; rfl
    · intro x pick
      cases Option.some.inj pick
      simp [Body.put,count,sep.diff,zero]

theorem someOfAny {v : Option α} {p : α → Bool} (h : v.any p = true) :
    ∃ x, v = some x ∧ p x = true := by
  cases v with
  | none => contradiction
  | some x => exact ⟨x,rfl,h⟩

theorem increment_known (ticks : Clock r.iteration ctx s) (known : Known fs s ctx.i)
    (priv : privateCells r forms) (rise : (written vs fs (advances r)).any (fun out => decide (shifted r.gate.delta out forms))) :
    ∃ after_, Body.increment .specified vs s r.iteration = some after_ ∧
      Clock r.iteration (ctx.next r.gate.delta) after_ ∧ Known forms after_ (ctx.i+r.gate.delta) := by
  obtain ⟨revised,step,rise⟩ := someOfAny rise
  have post := of_decide_eq_true rise
  cases h : r.iteration with
  | none =>
    simp [advances,h,written] at step
    subst revised
    exact ⟨s,rfl,by simp [Clock],known.shift post⟩
  | some it =>
    have sep := separate h priv
    simp [advances,h] at step
    obtain ⟨work,ran,facts⟩ := writes known step
    have lap := (Body.writes_keeps _ sep.increment ran).trans (ticks it h).1
    have laps := (Body.writes_keeps _ sep.limit ran).trans (ticks it h).2
    refine ⟨Body.put work it.lap (.word (ctx.lap+1)),?_,?_,Known.preserve (facts.shift post) sep.lap⟩
    · simp [Body.increment,ran,ofCell lap]
    · intro x pick
      cases Option.some.inj pick
      simp [Body.put,Cursor.next,sep.diff,laps]

end ViveProofs.ABI.Mapped.Bodies.Ordered
