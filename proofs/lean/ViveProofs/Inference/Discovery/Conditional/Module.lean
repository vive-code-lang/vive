-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Script
import ViveProofs.Inference.Discovery.Module

/-! A module's guarded clauses are derived from the statements
    of each declaration in its prepared signature environment.
    The private-input worklist returns exactly their forced
    types, including projected actuals of nested calls. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Traversal (sequence)

private def bindFormal (vars : Variables) (p : Formal) := vars.insert p.1.text p.2.1

def bindings (f : Signature) := f.params.toList.foldl bindFormal {}

private theorem loaded (ps : List Formal) (q : Snapshot old) :
    (sequence loadFormal ps q).2 = {q with locals := ps.foldl bindFormal q.locals} := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih =>
    change (sequence loadFormal ps (introduce q p.1 p.2.1)).2 = _
    rw [ih]
    rfl

theorem active_formals (f : Signature) (q : Snapshot old) (blank : q.locals = {}) :
    (parameters f q).2 = {q with locals := bindings f} := by
  rw [loadFormals,loaded,blank]
  rfl

private theorem frame (fs : List Formal) (start : Frame n lang vars) (bounded : ∀ p ∈ fs, p.2.1 < n) :
    Frame n lang (fs.foldl bindFormal vars) := by
  induction fs generalizing vars with
  | nil => exact start
  | cons f fs ih =>
    exact ih (start.insert (bounded f (.head _)) f.1.text) (fun _ mem => bounded _ (.tail _ mem))

theorem formal_slots (hs : Headers n lang) (bound : HeaderSlots n f) : Frame n lang (bindings f) :=
  frame _ ⟨hs,by simp⟩ (by simpa using bound.2)

def Procedure (lang : Language) (d : Decl) (cs : Clauses) :=
  match participant lang d with
  | none => cs = []
  | some (stmts,f) => Body lang f.result (bindings f) stmts.toList cs

structure Module (lang : Language) (n : Nat) (ds : Array Decl) (rules : Rules) : Prop where
  headers : Headers n lang
  bodies : ∀ d ∈ ds, Procedure lang d (rules d)

theorem Module.visits (h : Module lang n ds rules) (q : Snapshot old) (l : language q = lang)
    (sz : n ≤ width q) (b : bounded q) (blank : q.locals = {}) (i : Nat) (seen : i < ds.size) :
    Step n q (visit ds i q).2 (rules ds[i]) := by
  have proc := h.bodies ds[i] (Array.getElem_mem seen)
  unfold Procedure at proc
  rw [visit_cases,getElem!_pos ds i seen,l]
  cases which : participant lang ds[i] with
  | none =>
    simp only [which] at proc
    rw [proc]
    exact .skip sz b
  | some pair =>
    obtain ⟨body,f⟩ := pair
    simp only [which] at proc
    have slots := h.headers _ _ (participant_header which)
    let z := {q with locals := bindings f}
    have initial := (Step.skip sz b).locals (bindings f)
    have env : Incoming n lang (bindings f) z := ⟨formal_slots h.headers slots,l,rfl,sz,b⟩
    dsimp only
    rw [active_formals f q blank]
    exact initial.then (proc.scanned env slots.1)

def Profile (q : Problem) := Module (language (context q)) q.store.size

theorem Profile.scans (h : Profile q ds rules) (valid : Bounded q.store.forest.nodes) :
    Scans (language (context q)) q.store.size ds rules := by
  refine ⟨?_,fun q' => Module.visits h q'⟩
  intro d mem
  obtain ⟨i,b,rfl⟩ := Array.getElem_of_mem mem
  let w : PrivateInputs.Agenda := {watch := {},todo := [i],scheduled := #[]}
  let z := PrivateInputs.startScan (context q) w i [] rfl
  exact (Module.visits h z rfl (Nat.le_refl _) valid rfl i b).scope

theorem Profile.exact (h : Profile q ds rules) (bound : Bounded q.store.forest.nodes)
    (compatible : ExistsModel (ModelSet q ds rules)) : Exact q ds rules (discover q ds) :=
  discover_exact (h.scans bound) bound compatible

theorem inferred_iff (h : Profile q ds rules) (bound : Bounded q.store.forest.nodes)
    (compatible : ExistsModel (ModelSet q ds rules)) (slot : i < q.store.size) (ty : Ty) :
    reported (discover q ds) i = some ty ↔ Forced (ModelSet q ds rules) i ty :=
  (h.exact bound compatible).principal slot ty

theorem Profile.reorder (h : Profile q ds rules) (same : ∀ d, d ∈ ds ↔ d ∈ es) : Profile q es rules :=
  ⟨h.headers,fun d mem => h.bodies d ((same d).mpr mem)⟩

theorem order_independent (profile : Profile q ds rules) (same : ∀ d, d ∈ ds ↔ d ∈ es)
    (bound : Bounded q.store.forest.nodes) (compatible : ExistsModel (ModelSet q ds rules)) (slot : i < q.store.size) :
    reported (discover q ds) i = reported (discover q es) i :=
  order (profile.scans bound) ((profile.reorder same).scans bound) bound compatible same slot

end ViveProofs.Inference.Discovery.Conditional
