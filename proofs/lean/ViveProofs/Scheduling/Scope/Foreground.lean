-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Tail

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

/-- The expression mentions no await in the caller’s evaluation context.
    For calls and matches, every argument and every arm must meet this
    condition. A spawned body has its own lexical scope. -/
def Independent : Expr → Prop
  | .awaitTask .. => False
  | .unary _ e | .field e _ | .propagate _ e => Independent e
  | .binary _ a b | .index a _ b => Independent a ∧ Independent b
  | .window a _ b c => (Independent a ∧ Independent b) ∧ Independent c
  | .call _ args => ∀ v, (_mem : v ∈ args) → Independent v
  | .matchValue _ e arms => Independent e ∧ ∀ arm, (_mem : arm ∈ arms) → Independent arm.2.2.2
  | _ => True
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have sm := Array.sizeOf_lt_of_mem _mem; omega
    | obtain ⟨a,b,c,d⟩ := arm; have sm := Array.sizeOf_lt_of_mem _mem; simp at sm ⊢; omega

private theorem eachArm {arms : Array (Token × Array Token × Token × Expr)} :
    arms.attach.any (fun a => awaits a.val.2.2.2) 0 arms.size = false ↔
    ∀ a ∈ arms, awaits a.2.2.2 = false := by
  rw [← Array.size_attach (xs := arms),Array.any_eq_false']
  simp

theorem independent_iff (expr : Expr) : Independent expr ↔ awaits expr = false := by
  induction expr using Independent.induct <;> simp_all [Independent,awaits,-Array.any_eq_false,Array.any_eq_false',eachArm]
  case case9 _ _ _ _ ih =>
    intro _
    constructor <;> intro h a b c d has
    · exact (ih a b c d has).mp (h a b c d has)
    · exact (ih a b c d has).mpr (h a b c d has)

/-- A foreground binding is the direct call immediately following
    the launches when its arguments contain no lexical await. -/
inductive Foreground : Stmt → Worker → Prop where
  | bind (plain : ∀ arg ∈ args, Independent arg) :
      Foreground (.bind name ann (.call f args)) ⟨name,ann,.call f args⟩

private theorem independentArgs {xs : Array Expr} :
    xs.any awaits = false ↔ ∀ arg ∈ xs, Independent arg := by
  rw [Array.any_eq_false']
  simp [independent_iff]

theorem foreground_iff : foreground? st = some w ↔ Foreground st w := by
  constructor
  · intro ok
    unfold foreground? at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i plain
    cases ok
    exact .bind (independentArgs.mp (by simpa using plain))
  · rintro ⟨plain⟩
    simp [foreground?,independentArgs.mpr plain]

def Follows (candidate : Option Stmt) (worker : Option Worker) :=
  ∀ w, worker = some w ↔ ∃ st, candidate = some st ∧ Foreground st w

theorem follows_iff : Follows st w ↔ st.bind foreground? = w := by
  unfold Follows
  cases st with
  | none => cases w <;> simp
  | some st =>
    simp only [Option.some.injEq,exists_eq_left',← foreground_iff,Option.bind_some]
    cases h : foreground? st <;> cases w <;> simp [h]
    rename_i a b
    constructor
    · intro eq; exact (eq _).mp rfl
    · intro eq; cases eq; simp

end ViveProofs.Scheduling.Scope
