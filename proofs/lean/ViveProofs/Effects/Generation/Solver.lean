-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Generation.State

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

attribute [effect_steps] Records.pure Records.get Records.lift Records.error

@[effect_steps] theorem fresh_records (t) : Records False (fresh t) := by
  unfold fresh
  preserves_scopes

@[effect_steps] theorem typeOf_records (v) : Records False (typeOf v) := by
  unfold typeOf
  preserves_scopes

@[effect_steps] theorem known_records (s v m) : Records False (known s v m) := by
  unfold known
  preserves_scopes

@[effect_steps] theorem require_records (c) : Records False (require c) := by
  unfold require
  preserves_scopes

@[effect_steps] theorem stored_records (e) : Records False (stored e) := by
  unfold stored
  preserves_scopes

@[effect_steps] theorem settled_records (s) : Records False (settled s) := by
  unfold settled
  preserves_scopes

@[effect_steps] theorem samePending_records (s p) : Records False (samePending s p) := by
  unfold samePending
  preserves_scopes

@[effect_steps] theorem incompatible_records (site a b) : Records False (incompatible (α := α) site a b) :=
  Records.error

@[effect_steps] theorem combine_records (site a b) : Records False (combine site a b) := by
  unfold combine
  preserves_scopes

@[effect_steps] theorem equate_records (s e) : Records False (equate s e) := by
  constructor
  intro q x z h
  unfold Reads equate at h
  split at h <;> cases h
  exact Change.fixed rfl rfl

@[effect_steps] theorem specify_records (s v t) : Records False (specify s v t) :=
  equate_records ..

@[effect_steps] theorem unify_records (s v w) : Records False (unify s v w) :=
  equate_records ..

@[effect_steps] theorem track_records (s) : Records False (track s) := by
  unfold track
  preserves_scopes

@[effect_steps] theorem lookup_records (t) : Records False (lookup t) := by
  unfold lookup
  preserves_scopes

theorem nested_records {op : Solve α} (h : Records event op) : Records event (nested op) := by
  unfold nested
  apply Records.before Records.get
  intro _
  apply Records.before
  · preserves_scopes
  intro _
  apply Records.after h
  intro _
  preserves_scopes

private theorem reads_set (next : Problem) : Reads (set next) q (v : Unit) z ↔ next = z := by
  cases v
  exact ViveProofs.Parser.reads_set

private theorem no_atSite : ¬Reads (atSite s code msg) q (v : α) z := by intro h; cases h

@[effect_steps] theorem bind_records (t v i p) : Records False (Elaboration.bind t v i p) := by
  unfold Elaboration.bind
  refine Records.before (track_records _) ?_
  intro _
  constructor
  intro q x z h
  simp [ViveProofs.Parser.reads_ite, no_atSite, reads_set, and_assoc, exists_eq_left', exists_and_left] at h
  obtain ⟨_,rfl⟩ := h
  exact Change.fixed rfl rfl

@[effect_steps] theorem bindObservation_records (t) : Records False (bindObservation t) := by
  unfold bindObservation
  refine Records.before (fresh_records _) ?_
  intro _
  constructor
  intro q x z h
  simp [ViveProofs.Parser.reads_ite, no_atSite, reads_set, and_assoc, exists_eq_left', exists_and_left] at h
  obtain ⟨_,rfl,_⟩ := h
  exact Change.fixed rfl rfl

@[effect_steps] theorem awaitObservation_records (t) : Records False (awaitObservation t) := by
  constructor
  intro q x z h
  simp only [awaitObservation, reads_bind, ViveProofs.Parser.reads_get, and_assoc, exists_eq_left'] at h
  cases found : q.locals[t.text]? <;> simp [found, ViveProofs.Parser.reads_ite, no_atSite, reads_set, and_assoc, exists_eq_left', exists_and_left] at h
  obtain ⟨_,_,_,rfl,_⟩ := h
  exact Change.fixed rfl rfl

/-- Writing a procedure annotation is sound once the invocation has
    established its edge. Every other annotation can be written directly. -/
theorem note_change (read : Reads (note site var target) q x z)
    (edge : ∀ n, target = some (.procedure n) → n ∈ q.calls)
    (request : ∀ n, target = some (.procedure n) → n ∈ q.templates →
      Request q.templateCalls q.functionName site.key n) : Change q z False := by
  unfold note at read
  obtain ⟨_,u,first,write⟩ := (reads_bind ..).mp read
  have step := (track_records _).success first
  cases write
  refine ⟨step.task,step.eligibility,False.elim,step.calls,?_,step.owner,⟨step.queue.templates,step.queue.ordered⟩,?_⟩
  · intro old key v name hit
    simp only [Std.HashMap.getElem?_insert] at hit
    split at hit
    · cases hit
      exact step.calls _ (edge name rfl)
    · exact step.covered old key v name hit
  · intro old key v name hit mem
    simp only [Std.HashMap.getElem?_insert] at hit
    split at hit
    next same =>
      cases hit
      have atKey := beq_iff_eq.mp same
      subst key
      exact step.carries (request _ rfl (step.queue.templates ▸ mem))
    next => exact step.queued old key v name hit mem

@[effect_steps] def procedure? : Option CallTarget → Option String
  | some (.procedure name) => some name
  | _ => none

@[effect_steps] theorem note_records {target} (plain : procedure? target = none) :
    Records False (note site v target) := by
  constructor
  intro q x z h
  apply note_change h <;> rintro n rfl <;> cases plain

@[effect_steps] theorem physical_records (e bound code) : Records False (physical e bound code) := by
  unfold physical
  preserves_scopes

theorem branches_no_scope (site : Site) (arms : Array α) (action : α → Solve Bool)
    (h : ∀ a, Records False (action a)) : Records False (branches site arms action) := by
  unfold branches nested
  preserves_scopes

private theorem Change.insert (sameTask : z.task = q.task) (eligibility : eligible z = eligible q) (sameExprs : z.exprs = q.exprs)
    (added : z.calls = q.calls.insert n) (owner : z.functionName = q.functionName) (queue : Queue q z) :
    Change q z False := by
  have grows (name : String) (mem : name ∈ q.calls) : name ∈ z.calls := by simp [added, mem]
  refine ⟨by simp [sameTask],eligibility,False.elim,grows, fun h k v n hit => grows n (h k v n (sameExprs ▸ hit)), owner, queue, ?_⟩
  unfold Queued
  rw [queue.templates,owner,sameExprs]
  exact fun h => h.grow queue.ordered

@[effect_steps] theorem record_name (n : String) : Records False (modify fun q => {q with calls := q.calls.insert n}) := by
  apply Records.modify
  intro q
  exact Change.insert rfl rfl rfl rfl rfl (.same rfl rfl)

/-- Register the selected name before annotating its site. In a template
    invocation the result slot is determined between these two updates. -/
theorem procedure_change {read : Solve Var} (payload : Records False read) (put : Problem → Problem)
    (task : (put q).task = q.task) (eligibility : eligible (put q) = eligible q)
    (sites : (put q).exprs = q.exprs) (added : (put q).calls = q.calls.insert n)
    (owner : (put q).functionName = q.functionName) (queue : Queue q (put q))
    (claimed : n ∈ (put q).templates → Request (put q).templateCalls (put q).functionName site.key n)
    (h : Reads (do modify put; note site (← read) (some (.procedure n))) q x z) : Change q z False := by
  obtain ⟨_,_,update,rest⟩ := (reads_bind ..).mp h
  cases update
  obtain ⟨_,_,slot,write⟩ := (reads_bind ..).mp rest
  have first := Change.insert task eligibility sites added owner queue
  have mid := payload.success slot
  have last := note_change write (by
    rintro _ eq
    cases eq
    exact mid.calls _ (by simp [added])) (by
    rintro _ eq mem
    cases eq
    exact mid.carries (claimed (mid.queue.templates ▸ mem)))
  simpa only [false_or] using (first.then mid).then last

end ViveProofs.Effects.Generation
