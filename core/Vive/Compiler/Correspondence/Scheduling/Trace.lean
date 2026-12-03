-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Interleave

/-! Record every selected operation and the complete observable state
    after it, including a failed attempt. A silent jump is the only
    transition excluded from the event list. Recording a failed visit
    retains the successful prefix that preceded it. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Task)

abbrev Runner (σ : Type) := Nat → Stepper σ

def project (see : σ → α) (v : Task × σ) := (snapshot v.1,see v.2)

structure Event (α : Type) where
  tick : Nat
  action : Action
  after : Result (Snapshot × α)

structure History (σ α : Type) where
  events : List (Event α)
  result : Result (Task × σ)

def History.observe (see : σ → α) (history : History σ α) :=
  (history.events,history.result.map (project see))

def record (see : σ → α) (tick : Nat) (label : Option Action) (result : Result (Task × σ)) : History σ α :=
  {events := label.toList.map (fun a => ⟨tick,a,result.map (project see)⟩),result}

/-- Concatenate the actions and use the state of the last visit. -/
def History.then (first : History σ α) (rest : Task → σ → History σ α) : History σ α :=
  match first.result with
  | .error _ => first
  | .ok (t,s) => let last := rest t s; ⟨first.events ++ last.events,last.result⟩

variable {σ τ α : Type} {f : Runner σ} {g : Runner τ} {rel : σ → τ → Prop}
  {see : σ → α} {view : τ → α}

def trace (runner : Runner σ) (see : σ → α) (t : Task) (s : σ) : List Nat → History σ α
  | [] => ⟨[],.ok (t,s)⟩
  | tick :: rest =>
    let out := Scheduler.visit (runner tick) tick s t
    (record see tick (action tick t) out).then (fun t s => trace runner see t s rest)

private theorem History.then_assoc (first : History σ α) :
    (first.then left).then right = first.then (fun t s => (left t s).then right) := by
  unfold History.then
  cases prior : first.result with
  | error _ => simp_all
  | ok v =>
    obtain ⟨t,s⟩ := v
    cases h : (left t s).result <;> simp [h,List.append_assoc]

theorem trace_append (ticks : List Nat) :
    trace f see t s (ticks ++ rest) = (trace f see t s ticks).then (fun t s => trace f see t s rest) := by
  induction ticks generalizing t s with
  | nil => rfl
  | cons i ticks ih => simp only [List.cons_append,trace,ih,History.then_assoc]

private theorem Segment.count (span : Segment (f tick) tick t s label out) :
    ∃ n, trace f see t s (List.replicate n tick) = record see tick label out := by
  induction span with
  | stay => exact ⟨0,rfl⟩
  | @one t s =>
    refine ⟨1,?_⟩
    simp only [List.replicate_succ,List.replicate_zero,trace,History.then,record]
    cases Scheduler.visit (f tick) tick s t <;> simp
  | delay silent step _ _ ih =>
    obtain ⟨n,run⟩ := ih
    refine ⟨n+1,?_⟩
    simp only [List.replicate_succ,trace,step,silent,record,History.then]
    exact run

/-- Replace each tick by a finite run of the same tick. Zero copies
    mean a source jump had no target instruction to visit. The tick
    numbers attached to observable actions are preserved. -/
inductive Retimed : List Nat → List Nat → Prop where
  | nil : Retimed [] []
  | cons (count : Nat) (rest : Retimed xs ys) : Retimed (tick :: xs) (List.replicate count tick ++ ys)

theorem Retimed.id (ticks : List Nat) : Retimed ticks ticks := by
  induction ticks with
  | nil => exact .nil
  | cons _ _ ih => exact .cons 1 ih

theorem Advance.project (ran : Advance p scope rel l r)
    (views : ∀ x y, rel x y → see x = view y) :
    l.map (project see) = r.map (project view) :=
  ran.projection _ _ fun _ _ h => Prod.ext h.1.snapshot_eq (views _ _ h.2)

def TogetherTrace (p : Checked) (scope : Scope) (rel : σ → τ → Prop) (l : History σ α) (r : History τ α) :=
  l.events = r.events ∧ Advance p scope rel l.result r.result

theorem TogetherTrace.observe (pair : TogetherTrace p scope rel a b)
    (views : ∀ x y, rel x y → see x = view y) :
    History.observe see a = History.observe view b :=
  Prod.ext pair.1 (pair.2.project views)

private theorem Advance.recorded (ran : Advance p scope rel l r)
    (views : ∀ x y, rel x y → see x = view y) :
    TogetherTrace p scope rel (record see tick label l) (record view tick label r) :=
  ⟨by simp only [record,ran.project views],ran⟩

private theorem TogetherTrace.append (pair : TogetherTrace p scope rel a b)
    (more : ∀ x y, Together p scope rel x y → ∃ ticks', Retimed rest ticks' ∧
      TogetherTrace p scope rel (trace f see x.1 x.2 rest) (trace g view y.1 y.2 ticks')) :
    ∃ ticks', Retimed rest ticks' ∧ TogetherTrace p scope rel
      (a.then (fun t s => trace f see t s rest)) (b.then (fun t s => trace g view t s ticks')) := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  obtain ⟨events,last⟩ := pair
  dsimp only at events
  cases x <;> cases y <;> try contradiction
  · exact ⟨rest,.id rest,events,last⟩
  · obtain ⟨ticks',schedule,notes,next⟩ := more _ _ last
    exact ⟨ticks',schedule,by simp only [History.then,events,notes],next⟩

/-- For any sequence of scheduler choices in the first graph, the
    second can replay the action of each selected worker. Only the
    multiplicity of an individual tick may change. -/
theorem Tasks.history (pair : Tasks p scope t u) (states : rel s v)
    (views : ∀ x y, rel x y → see x = view y)
    (steps : ∀ tick, Handlers p scope rel (f tick) (g tick)) (ticks : List Nat) :
    ∃ other, Retimed ticks other ∧ TogetherTrace p scope rel
      (trace f see t s ticks) (trace g view u v other) := by
  induction ticks generalizing t u s v with
  | nil => exact ⟨[],.nil,rfl,pair,states⟩
  | cons tick rest ih =>
    obtain ⟨out,span,ran⟩ := pair.transfer (tick := tick) (steps tick) states
    obtain ⟨n,recorded⟩ := span.count (see := view)
    have first := ran.recorded (tick := tick) (label := action tick t) views
    obtain ⟨tail,retimed,eq⟩ := first.append (fun _ _ h => ih h.1 h.2)
    exact ⟨List.replicate n tick ++ tail,.cons n retimed,by rw [trace,trace_append,recorded]; exact eq⟩

theorem trace_result :
    (trace f see t s (tick :: rest)).result = (do
      let (t,s) ← Scheduler.visit (f tick) tick s t
      (trace f see t s rest).result) := by
  simp only [trace,record,History.then]
  cases Scheduler.visit (f tick) tick s t <;> rfl

theorem Tasks.action_eq (h : Tasks p ⟨names,.clock,may⟩ l r) : action tick l = action tick r := by
  induction h generalizing tick with
  | active pair => exact Ready.operation_eq pair.site.rule pair
  | ret | fault => rfl
  | joining _ _ l r li ri =>
    simp only [action,turn,l.phase_eq,r.phase_eq,li,ri]

private theorem TogetherTrace.follow {k : Task → σ → History σ α} {h : Task → τ → History τ α}
    (pair : TogetherTrace p scope rel a b) (more : ∀ x y, Together p scope rel x y →
      TogetherTrace p scope rel (k x.1 x.2) (h y.1 y.2)) :
    TogetherTrace p scope rel (a.then k) (b.then h) := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  obtain ⟨events,last⟩ := pair
  dsimp only at events
  cases x <;> cases y <;> try contradiction
  · exact ⟨events,last⟩
  · obtain ⟨notes,next⟩ := more _ _ last
    exact ⟨by simp only [History.then,events,notes],next⟩

theorem Tasks.clock (pair : Tasks p ⟨names,.clock,may⟩ t u) (states : rel s v)
    (views : ∀ x y, rel x y → see x = view y)
    (steps : ∀ tick, Handlers p ⟨names,.clock,may⟩ rel (f tick) (g tick)) (ticks : List Nat) :
    TogetherTrace p ⟨names,.clock,may⟩ rel (trace f see t s ticks) (trace g view u v ticks) := by
  induction ticks generalizing t u s v with
  | nil => exact ⟨rfl,pair,states⟩
  | cons tick rest ih =>
    have next := pair.visit (tick := tick) states (fun _ _ link => (steps tick).pair _ _ _ _ states link link.site.rule)
    rw [trace,trace,pair.action_eq]
    exact (next.recorded views).follow (fun _ _ h => ih h.1 h.2)

end Vive.Compiler.Correspondence.Scheduling
