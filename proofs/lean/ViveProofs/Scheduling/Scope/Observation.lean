-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Pass
import Vive.Surface.Elaboration.Expressions

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Elaboration ViveProofs.Parser

@[simp] theorem modified (x : Unit) (s t : Problem) (f : Problem → Problem) :
    Reads (modify f) s x t ↔ f s = t := by cases x; exact reads_modify f

@[simp] private theorem assigned (x : Unit) (s t r : Problem) : Reads (set r) s x t ↔ t = r := by
  cases x
  simp [eq_comm]

@[simp] theorem atSite_failed {s t : Problem} {v : α} : ¬ Reads (atSite site code reason) s v t := by
  intro ok
  cases ok

@[simp] theorem settled_iff {x : Unit} : Reads (settled site) s x t ↔ s.pending.isEmpty ∧ s = t := by
  cases x
  simp [settled,reads_ite,atSite_failed,and_assoc,and_comm]

theorem pending_iff : Reads (samePending site prior) s () t ↔
    prior.size = s.pending.size ∧ prior.all s.pending.contains ∧ s = t := by
  simp [samePending,reads_ite,atSite_failed,and_assoc]

/-- The solver consumes a live observation only at the loop depth
    where the scope began. It records the original binding token and
    returns the payload's inference variable. -/
theorem await_iff : Reads (awaitObservation name) s v t ↔
    ∃ local_, s.locals[name.text]? = some local_ ∧ local_.observation ∧ s.pending.contains name.text ∧
      s.inside = s.taskDepth ∧ v = local_.var ∧
      t = {s with pending := s.pending.erase name.text,origins := s.origins.insert name.toSite.key local_.token} := by
  simp only [awaitObservation,reads_bind,reads_get]
  simp
  cases h : s.locals[name.text]? with
  | none => simp [h,atSite_failed]
  | some l =>
    simp [h,reads_ite,atSite_failed,and_assoc]
    intro _ _ _
    rw [eq_comm (a := l.var),and_comm]

/-- No other observation is consumed. A second read requires a new
    launch of that lexical name. -/
theorem consumed (ok : Reads (awaitObservation name) s v t) :
    ∀ x, x ∈ t.pending ↔ x ≠ name.text ∧ x ∈ s.pending := by
  obtain ⟨l,_,_,_,_,_,rfl⟩ := await_iff.mp ok
  intro x
  change x ∈ s.pending.erase name.text ↔ _
  rw [Std.HashSet.mem_erase,beq_eq_false_iff_ne,ne_comm]

theorem unique {again : Token} (ok : Reads (awaitObservation name) s v t) (same : again.text = name.text) :
    ¬ Reads (awaitObservation again) t w u := by
  intro twice
  obtain ⟨_,_,_,live,_⟩ := await_iff.mp twice
  exact ((consumed ok again.text).mp (by simpa using live)).1 same

private theorem allocates : Reads (fresh ty) s v t ↔
    (s.store.fresh ty).1 = v ∧ {s with store := (s.store.fresh ty).2} = t := by
  change EStateM.Result.ok (s.store.fresh ty).1 {s with store := (s.store.fresh ty).2} = .ok v t ↔ _
  simp

/-- A fresh observation binds its inference variable and stores the
    declaration token as the identity for later reads. -/
theorem registered (ok : Reads (bindObservation name) s v t) :
    name.text ∉ s.scope ∧ t.pending = s.pending.insert name.text ∧
    t.locals[name.text]? = some {token := name,var := v,observation := true} ∧
    t.origins[name.toSite.key]? = some name := by
  unfold bindObservation at ok
  simp [reads_ite,allocates,and_assoc] at ok
  obtain ⟨absent,rfl,rfl⟩ := ok
  exact ⟨by change ¬s.scope.contains name.text; simp [absent],rfl,by simp,by simp⟩

/-- Evidence for one accepted await. The live name, its lexical
    origin and its inferred type all refer to one observation. -/
structure Awaited (name : Token) (s : Problem) (v : Var) (t : Problem) : Prop where
  withinLoop : s.inside = s.taskDepth
  live : name.text ∈ s.pending
  used : t.pending = s.pending.erase name.text
  bound : ∃ l, s.locals[name.text]? = some l ∧ l.observation ∧ v = l.var ∧ t.origins[name.toSite.key]? = some l.token

theorem noted (ok : Reads (note site v target) s w t) :
    w = v ∧ t.pending = s.pending ∧ t.origins = s.origins := by
  unfold note track at ok
  split at ok <;> cases ok <;> exact ⟨rfl,rfl,rfl⟩

theorem await_core (ok : Reads (expressionCore (.awaitTask op value) expected) s v t) :
    ∃ name, value = .name name ∧ Awaited name s v t := by
  rw [expressionCore.eq_def] at ok
  cases value <;> try exact (atSite_failed ok).elim
  case name name =>
    obtain ⟨_,_,consume,stamp⟩ := (reads_bind ..).mp ok
    obtain ⟨rfl,live,origins⟩ := noted stamp
    obtain ⟨l,bound,flag,registered,within,rfl,rfl⟩ := await_iff.mp consume
    exact ⟨name,rfl,within,registered,live,l,bound,flag,rfl,by simp [origins]⟩

/-- Ordinary name lookup excludes observation variables. -/
theorem lookup_plain (ok : Reads (Elaboration.lookup name) s l t) :
    s.locals[name.text]? = some l ∧ l.observation = false := by
  unfold Elaboration.lookup at ok
  obtain ⟨_,u,traced,read⟩ := (reads_bind ..).mp ok
  have same : u.locals = s.locals := by
    unfold track at traced
    split at traced <;> cases traced <;> rfl
  simp [same] at read
  obtain ⟨_,_,⟨rfl,rfl⟩,read⟩ := read
  cases h : u.locals[name.text]? <;> simp [h,reads_ite] at read
  obtain ⟨plain,_,rfl⟩ := read
  exact ⟨same ▸ h,plain⟩

end ViveProofs.Scheduling.Scope
