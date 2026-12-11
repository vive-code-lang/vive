-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.State
import ViveProofs.Inference.Bodies.Syntax
import ViveProofs.Inference.Discovery.Domains

/-! An ordinary call shares its signature cells, and
    a conversion anchors its result at the declared
    target. Both preserve the range of known types. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open Discovery (Language)
open PrivateInputs (Snapshot probe Agenda)

def Selected (lang : Language) (n : Token) :=
  Discovery.Unambiguous lang n ∧ ∃ f, Calls.Named lang.calls n (.procedure f)

def SupportedHead (p : Ty → Prop) (lang : Language) (n : Token) := Selected lang n ∨
  ∃ t, Discovery.Unambiguous lang n ∧ Calls.Named lang.calls n (.conversion t) ∧ p t

def Probes (old : Agenda → Prop) (p : Ty → Prop) (lang : Language) (e : Expr) :=
  ∀ expect defer, Keeps p lang (probe (old := old) e expect defer)

private theorem arguments {xs : Array Expr} (each : ∀ x ∈ xs, Probes old p lang x) (f : Signature) :
    Keeps p lang (Discovery.procArgs (old := old) xs f) := by
  rw [Discovery.procArgs_sequence]
  apply Keeps.sequence
  intro pair mem
  exact Keeps.discard (each _ (Array.mem_toList.mp (List.of_mem_zip mem).1) _ _)

scoped macro "probe_inside" : tactic => `(tactic| repeat' first
  | (simp only [*]; done)
  | with_reducible apply_assumption (config := { exfalso := false })
  | with_reducible apply Keeps.attach
  | with_reducible apply Keeps.local_
  | with_reducible apply Keeps.pure
  | with_reducible apply Keeps.blank
  | with_reducible apply Keeps.fixed
  | with_reducible apply Keeps.bind
  | with_reducible apply Keeps.discard
  | with_reducible apply Keeps.scope
  | split
  | intro)

theorem probe_range (h : Term allowed e) (heads : ∀ n, allowed n → SupportedHead p lang n) (boolean_ : p boolTy) :
    Probes old p lang e := by
  induction h with
  | literal => intro expect defer; rw [probe.eq_2]; exact Keeps.bind Keeps.blank fun v => Keeps.attach v expect
  | boolean => intro expect defer; rw [probe.eq_3]; exact Keeps.bind (Keeps.fixed boolean_) fun v => Keeps.attach v expect
  | @name t =>
    intro expect defer q init
    simp only [probe.eq_1,Discovery.state_bind,Discovery.state_get]
    cases q.locals[t.text]? with
    | some v => exact Keeps.attach v expect q init
    | none => exact Keeps.attach _ expect _ (Keeps.blank q init)
  | unary _ _ ih =>
    intro expect defer
    rw [probe.eq_7]
    unfold Probes at ih
    change p (.named "Bool") at boolean_
    probe_inside
  | binary _ _ _ ih i2 | predicate _ _ _ ih i2 =>
    intro expect defer
    rw [probe.eq_8]
    unfold Probes at ih i2
    change p (.named "Bool") at boolean_
    probe_inside
  | @call fn args permit _ ih =>
    intro expect defer q init
    rcases heads _ permit with ⟨ok,f,which⟩ | ⟨ty,ok,which,anchor⟩
    · rw [←init.language] at ok which
      rw [Discovery.probe_procedure ok which]
      exact Keeps.attach _ _ _ (arguments ih f _ (Keeps.ask _ q init))
    rw [←init.language] at ok which
    rw [Discovery.probe_selected ok which,Discovery.perform_conversions]
    let visit := fun a => discard (probe (old := old) a)
    have each : Keeps p lang (Traversal.sequence visit args.toList) :=
      Keeps.sequence fun a hit => Keeps.discard (ih a (Array.mem_toList.mp hit) _ _)
    have next := each _ (Keeps.ask expect q init)
    exact Keeps.attach _ _ _ (Keeps.fixed anchor _ next)

end ViveProofs.Inference.Bodies.Checking
