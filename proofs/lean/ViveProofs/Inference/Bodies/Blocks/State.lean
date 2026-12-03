-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Term

/-! A block interprets the incoming and outgoing lexical
    environments in the same assignment. The intermediate
    environment of a statement is visible to its successor. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Delta := fun q z cs => Change q z cs .block

def observe (action : Solve α) : Solve (α × Problem) := do
  let value ← action
  return (value,←get)

def output (α : Type) : Reading (α × Problem) (α × World) :=
  ⟨fun x σ => (x.1,world x.2 σ),fun n x => Captures n (world x.2),fun bound σ τ eq => Prod.ext rfl (bound σ τ eq)⟩

abbrev Tracks (q : Problem) (ctx : Assignment → γ) (spec : Rule γ (α × World)) (action : Solve α) :=
  Defines (output α) q ctx spec (observe action q) .block

theorem observe_ok (h : action q = .ok x z) : observe action q = .ok (x,z) z := by
  unfold observe
  change EStateM.bind action _ q = _
  rw [EStateM.bind,h]
  rfl

theorem observe_error (h : action q = .error msg z) : observe action q = .error msg z := by
  unfold observe
  change EStateM.bind action _ q = _
  rw [EStateM.bind,h]

private theorem end_state (h : observe action q = .ok (x,t) z) : t = z := by
  cases run : action q with
  | error => rw [observe_error run] at h; cases h
  | ok => rw [observe_ok run] at h; cases h; rfl

theorem quiet (start : Ready z) (eq : Same q z .block) (store : z.store = q.store)
    (checks : z.constraints = q.constraints) : Delta q z [] :=
  ⟨start,eq,by simp [store],by simp [checks],by simp [Scoped],by rw [store]; exact fun _ h => h⟩

theorem Tracks.value {value : γ → α × World} {action : Solve α}
    (ctx : Context allowed q) (run : action q = .ok x z) (step : Delta q z [])
    (preserve : ∀ σ, Model q.store σ → Model z.store σ) (hit : ∀ σ, (x,world z σ) = value (before σ)) :
    Tracks q before (Rule.value value) action := by
  unfold Tracks
  rw [observe_ok run]
  exact defines_value step preserve (ctx.after step).captures hit

theorem Tracks.congr {action : Solve α} (h : Tracks q before rule action)
    (eqv : ∀ σ t ds, rule (before σ) t ds ↔ rule' (before' σ) t ds) :
    Tracks q before' rule' action := Defines.congr h eqv

theorem keep (ctx : Context allowed q) (run : action q = .ok x z) (step : Change q z [])
    (eq : ∀ σ, Model q.store σ → Model z.store σ) :
    Tracks q (world q) (Rule.value (x,·)) action :=
  Tracks.value ctx run step.block eq (by simp [same_world step.same])

theorem Tracks.pure (ctx : Context allowed q) (v : α) :
    Tracks q (world q) (Rule.value (v,·)) (Pure.pure v) :=
  keep ctx rfl (Change.quiet ctx.ready rfl rfl rfl) (fun _ h => h)

theorem failed (run : op q = .error msg z) (no : ∀ σ t ds, Model q.store σ → ¬spec (ctx σ) t ds) :
    Tracks q ctx spec op := by
  unfold Tracks
  rw [observe_error run]
  exact no

/-- A pass that keeps the lexical scope yields the input frame. -/
def fixed (spec : Rule World α) : Rule World (α × World) := fun w out ds => spec w out.1 ds ∧ out.2 = w

theorem fixed_world {op : Solve α} (ctx : Context allowed q)
    (h : Defines (unchanged α) q (world q) spec (op q)) : Tracks q (world q) (fixed spec) op := by
  unfold Tracks
  cases run : op q with
  | error =>
    rw [run] at h
    rw [observe_error run]
    exact fun σ v ds model src => h σ v.1 ds model src.1
  | ok val z =>
    rw [run] at h
    rw [observe_ok run]
    obtain ⟨cs,gen⟩ := h
    have same := same_world gen.state.same
    refine ⟨cs,gen.state.block,(ctx.after gen.state).captures,?_,?_⟩
    · intro σ m
      exact ⟨gen.sound σ m,congrFun same σ⟩
    rintro σ ⟨x,w⟩ ds model ⟨ok,eq⟩
    obtain ⟨τ,sat,agree,read,uses⟩ := gen.complete σ x ds model ok
    exact ⟨τ,sat,agree,Prod.ext read ((congrFun same τ).trans ((ctx.captures σ τ agree).trans eq.symm)),uses⟩

def forget (spec : Rule γ (α × World)) : Rule γ α := fun g v ds => ∃ w, spec g (v,w) ds

theorem Tracks.forget {op : Solve α} (track : Tracks q ctx spec op) :
    Defines (unchanged α) q ctx (Blocks.forget spec) (op q) .block := by
  unfold Tracks at track
  cases run : op q with
  | error =>
    rw [observe_error run] at track
    rintro σ v ds model ⟨w,src⟩
    exact track σ (v,w) ds model src
  | ok val z =>
    rw [observe_ok run] at track
    obtain ⟨cs,gen⟩ := track
    refine ⟨cs,gen.state,trivial,fun σ h => ⟨world z σ,gen.sound σ h⟩,?_⟩
    rintro σ v ds model ⟨w,src⟩
    obtain ⟨τ,sat,agree,eq,uses⟩ := gen.complete σ (v,w) ds model src
    exact ⟨τ,sat,agree,congrArg Prod.fst eq,uses⟩

theorem after_value {read : Reading α β} {action : Solve α} {then_ : α → Solve δ} (scope : Captures q.store.size ctx)
    (h : Defines read q ctx first (action q))
    (k : ∀ v z cs, Generated read q ctx first v z cs → Tracks z (extended ctx read v) more (then_ v)) :
    Tracks q ctx (first.then more) (action >>= then_) := by
  unfold Tracks observe
  rw [bind_assoc]
  apply Defines.bind_run scope h.block
  intro v z _ ok _
  rw [ok] at h
  obtain ⟨_,made⟩ := h
  exact k v z _ made

private theorem split_observe {action : Solve α} {next : α → Solve β} :
    observe (action >>= next) = (observe action >>= fun x => observe (next x.1)) := by
  funext q
  dsimp only [observe,Bind.bind,EStateM.bind]
  cases action q <;> rfl

theorem Tracks.bind {act : Solve α} {next : α → Solve β} (scope : Captures q.store.size ctx)
    (first_ : Tracks q ctx first act)
    (second : ∀ x z cs, Delta q z cs → Tracks z (fun σ => (ctx σ,(x,world z σ))) after (next x)) :
    Tracks q ctx (first.then after) (act >>= next) := by
  unfold Tracks
  rw [split_observe]
  apply Defines.bind_run scope first_
  rintro ⟨x,u⟩ z cs hit gen
  cases end_state hit
  exact second _ _ _ gen.state

def sequence (first : Rule γ (α × World)) (next : α → Rule World (β × World)) :=
  first.then (fun g => next g.2.1 g.2.2)

theorem Tracks.sequence {act : Solve α} {next : α → Solve β} (scope : Captures q.store.size ctx)
    (first_ : Tracks q ctx rule act)
    (second : ∀ x z cs, Delta q z cs → Tracks z (world z) (rules x) (next x)) :
    Tracks q ctx (Blocks.sequence rule rules) (act >>= next) :=
  Tracks.bind scope first_ fun x z cs h => (second x z cs h).congr fun _ _ _ => Iff.rfl

end ViveProofs.Inference.Bodies.Blocks
