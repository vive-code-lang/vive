-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Metadata

/-! Registered keys are exactly those in the processed requests.
    The lexical target at each site is the worker selected for its
    latest occurrence, including requests added by another instance. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Effects.Generation (targetAt record_target)

def Appears (xs : List Occurrence) (k : Key) := ∃ c ∈ xs, c.key = k

private theorem does_appear (xs) (c : Occurrence) (k) : Appears (xs ++ [c]) k ↔ Appears xs k ∨ c.key = k := by
  simp [Appears, or_and_right, exists_or]

theorem locations_used (xs : List Occurrence) (k : Key) : locations xs k ≠ [] ↔ Appears xs k := by
  unfold locations
  rw [ne_eq, List.filterMap_eq_nil_iff]
  constructor
  · intro valid
    by_cases present : Appears xs k
    · exact present
    apply False.elim
    apply valid
    intro c mem
    have ne : c.key ≠ k := fun e => present ⟨c, mem, e⟩
    simp [ne]
  · rintro ⟨c, mem, eq⟩ none
    simpa [eq] using none c mem

def Instantiated (ns : Names) (name : String) := ∃ arg, (name, arg) ∈ ns

private theorem made (ns : Names) (k : Key) (worker key) :
    Instantiated (ns.insert k worker) key ↔ k.1 = key ∨ Instantiated ns key := by
  obtain ⟨owner, arg⟩ := k
  simp [Instantiated, Std.HashMap.mem_insert, exists_or]

def latest (xs : List Occurrence) (owner : String) (site : Nat × Nat) :=
  (xs.reverse.find? fun c => c.request.functionName == owner && c.request.site.key == site).map Occurrence.worker

private theorem last (xs : List Occurrence) (req : Occurrence) (owner site) :
    latest (xs ++ [req]) owner site =
      if req.request.functionName = owner ∧ req.request.site.key = site then some req.worker else latest xs owner site := by
  by_cases a : req.request.functionName = owner <;> by_cases b : req.request.site.key = site <;> simp [latest,a,b]

structure Links (xs : List Occurrence) (s : Instances) : Prop where
  used : ∀ k : Key, k ∈ s.names ↔ Appears xs k
  instantiated : ∀ name, name ∈ s.instantiated ↔ Instantiated s.names name
  targets : ∀ owner site, targetAt s owner site = latest xs owner site

theorem Links.empty (rows) : Links [] {rows} :=
  ⟨by simp [Appears], by simp [Instantiated], by simp [targetAt, latest]⟩

theorem Issued.used (h : Issued ts r a s q next z) (k : Key) :
    k ∈ next.names ↔ k ∈ s.names ∨ key r a = k := by
  cases h with
  | reused hit _ =>
    have bound : s.names[key r a]?.isSome := by simp [hit]
    have known_ : key r a ∈ s.names := by simpa using bound
    exact ⟨.inl, fun v => v.elim id (· ▸ known_)⟩
  | made => simp [Instances.record, created, Std.HashMap.mem_insert, or_comm]

theorem Issued.targets (h : Issued ts r a s q next z) (owner site) :
    targetAt next owner site =
      if r.functionName = owner ∧ r.site.key = site then some (issued s r a).worker else targetAt s owner site := by
  cases h with
  | reused hit _ => simp [record_target, issued, hit]
  | made missing _ _ _ _ _ _ _ _ =>
    rw [record_target]
    simp [issued,missing,created,targetAt]

theorem Issued.links (step : Issued ts r a s q next z) (h : Links xs s) : Links (xs ++ [issued s r a]) next := by
  constructor
  · intro k
    rw [step.used, h.used, does_appear]
    rfl
  · intro name
    cases step with
    | reused => exact h.instantiated name
    | made =>
      simp [Instances.record, created, Std.HashSet.mem_insert, Templates.made, h.instantiated]
  intro owner site
  rw [last, step.targets, h.targets]
  rfl

theorem Links.needed (h : Links xs s) (name : String) :
    name ∈ s.instantiated ↔ ∃ c ∈ xs, c.request.template.text = name := by
  rw [h.instantiated]
  constructor
  · rintro ⟨a, active⟩
    obtain ⟨c, member, eq⟩ := (h.used _).mp active
    exact ⟨c,member,congrArg Prod.fst eq⟩
  · rintro ⟨c, active, rfl⟩
    exact ⟨c.argument, (h.used _).mpr ⟨c,active,rfl⟩⟩

end ViveProofs.Inference.Templates
