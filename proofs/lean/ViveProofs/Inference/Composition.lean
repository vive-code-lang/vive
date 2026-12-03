-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Primitives

/-! Source equations compose in operand order. These rules quantify over
    ground types and the emitted demands; variable numbers are local to
    the production generator. -/

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification

theorem Captures.extend (h : Captures n ctx) (le : n ≤ m) : Captures m ctx :=
  fun _ _ eq => h _ _ (fun i hi => eq i (Nat.lt_of_lt_of_le hi le))

def Rule.guarded (p : γ → Prop) (after : Rule γ β) : Rule γ β :=
  fun g b ds => p g ∧ after g b ds

def Rule.prepend (request : γ → Demand) (after : Rule γ β) : Rule γ β :=
  fun g b ds => ∃ tail, ds = request g :: tail ∧ after g b tail

theorem Defines.guarded {action : Solve Unit} {next : Solve α} {dec : Reading α β} (scope : Captures q.store.size ctx)
    (h : Defines (unchanged Unit) q ctx (Rule.test test) (action q))
    (f : ∀ z cs, Change q z cs → Defines dec z ctx after (next z)) :
    Defines dec q ctx (Rule.guarded test after) ((action >>= fun _ => next) q) := by
  have result := Defines.bind (next := fun _ => next) (right := dec)
    (after := fun g => after g.1) scope h (fun _ _ _ old => (f _ _ old.state).congr (fun _ _ _ => Iff.rfl))
  exact result.congr (by simp [Rule.guarded, Rule.then, Rule.test, and_assoc])

theorem Defines.prepend {action : Solve Unit} {next : Solve α} {dec : Reading α β} (scope : Captures q.store.size ctx)
    (h : Defines (unchanged Unit) q ctx (Rule.emit req) (action q))
    (f : ∀ z cs, Change q z cs → Defines dec z ctx after (next z)) :
    Defines dec q ctx (Rule.prepend req after) ((action >>= fun _ => next) q) := by
  have result := Defines.bind (next := fun _ => next) (right := dec)
    (after := fun g => after g.1) scope h (fun _ _ _ old => (f _ _ old.state).congr (fun _ _ _ => Iff.rfl))
  exact result.congr (by simp [Rule.prepend, Rule.then, Rule.emit, and_comm])

theorem pure_var (ready : Ready q) (bound : i < q.store.size) (val : ∀ σ, σ i = pick (ctx σ)) :
    Defines variableRead q ctx (Rule.value pick) ((pure i : Solve Var) q) :=
  defines_value (Change.quiet ready rfl rfl rfl) (fun _ h => h) bound val

theorem note_var (ready : Ready q) (bound : i < q.store.size) (val : ∀ σ, σ i = pick (ctx σ))
    (site : Site) (target : Option CallTarget := none) :
    Defines variableRead q ctx (Rule.value pick) (note site i target q) :=
  (pure_var ready bound val).note site target

abbrev Ground := String → Rule Names Ty
abbrev One := String → Rule Ty Ty
abbrev Two := String → Rule (Ty × Ty) Ty

def Ground.unary (arg : Ground) (op : One) : Ground :=
  fun path names t ds =>
    ∃ a xs ys, arg path names a xs ∧ op path a t ys ∧ ds = xs ++ ys

def Ground.binary (left right : Ground) (op : Two) : Ground :=
  fun path names t ds =>
    ∃ a b xs ys zs, left path names a xs ∧ right path names b ys ∧
      op path (a,b) t zs ∧ ds = xs ++ ys ++ zs

def Generates (pass : Solve Var) (spec : Ground) : Prop :=
  ∀ q, Ready q → Defines variableRead q (named q) (spec q.path) (pass q)

def GeneratesOne (pass : Var → Solve Var) (spec : One) : Prop :=
  ∀ q i, Ready q → i < q.store.size →
    Defines variableRead q (fun σ => σ i) (spec q.path) (pass i q)

def GeneratesTwo (pass : Var → Var → Solve Var) (spec : Two) : Prop :=
  ∀ q i j, Ready q → i < q.store.size → j < q.store.size →
    Defines variableRead q (fun σ => (σ i, σ j)) (spec q.path) (pass i j q)

theorem Generates.unary (h : Generates child a) (finish : GeneratesOne op f) :
    Generates (child >>= op) (a.unary f) := by
  intro q ready
  have first := h q ready
  let next : Rule (Names × Ty) Ty := fun g => f q.path g.2
  have second (x z cs) (input : Generated variableRead q (named q) (a q.path) x z cs) :
      Defines variableRead z (extended (named q) variableRead x) next (op x z) := by
    have out := finish z x input.state.ready input.result
    rw [input.state.same.path] at out
    exact out.congr (fun _ _ _ => Iff.rfl)
  exact Defines.bind ready.captures first second

theorem Generates.binary (first : Generates left a) (second : Generates right b) (finish : GeneratesTwo op f) :
    Generates (do let x ← left; let y ← right; op x y) (a.binary b f) := by
  intro q ready
  let middle : Rule (Names × Ty) Ty := fun g => b q.path g.1
  let last : Rule ((Names × Ty) × Ty) Ty := fun g => f q.path (g.1.2, g.2)
  have next (x z cs) (l : Generated variableRead q (named q) (a q.path) x z cs) :
      Defines variableRead z (extended (named q) variableRead x) (middle.then last) ((right >>= op x) z) := by
    let ctx := extended (named q) variableRead x
    have mid : Defines variableRead z ctx middle (right z) := by
      have rhs := second z l.state.ready
      rw [l.state.same.path, l.state.same.named] at rhs
      exact rhs.congr (fun _ _ _ => Iff.rfl)
    apply Defines.bind (l.captures ready.captures) mid
    intro y u ds r
    have hx : x < u.store.size := Nat.lt_of_lt_of_le l.result r.state.size
    have out := finish u x y r.state.ready hx r.result
    rw [r.state.same.path, l.state.same.path] at out
    exact out.congr (fun _ _ _ => Iff.rfl)
  have both := Defines.bind (next := fun x => right >>= op x) ready.captures (first q ready) next
  refine both.congr ?_
  intro σ t ds
  constructor
  · rintro ⟨x, xs, _, l, ⟨y, ys, zs, r, op, rfl⟩, rfl⟩
    exact ⟨x, y, xs, ys, zs, l, r, op, (List.append_assoc ..).symm⟩
  · rintro ⟨x, y, xs, ys, zs, l, r, op, rfl⟩
    exact ⟨x, xs, _, l, ⟨y, ys, zs, r, op, rfl⟩, List.append_assoc ..⟩

end ViveProofs.Inference
