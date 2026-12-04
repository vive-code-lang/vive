-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Expression
import ViveProofs.Inference.Bodies.Occurrences.Derivation

/-! Each model of a successful read gives a lexical
    typing and its occurrence marks. A source derivation
    with compatible marks extends to a solver model
    realizing exactly those marks and operand demands. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

def TypedIn (q : Problem) (e : Expr) (i : Option Var) (σ : Assignment) (t : Ty) (uses : List Demand) :=
  Typed q.path (world q σ) e t uses ∧ ∀ j, i = some j → t = σ j

theorem generates (form : Term allowed e) (ctx : Context allowed q) (b : Slot q i) :
    Defines variableRead q id (TypedIn q e i) (expression e i q) := by
  cases i with
  | none => exact (form.read.value q ctx).congr (by simp [TypedIn,typing,basis])
  | some j => exact (form.read.expected q j ctx (b _ rfl)).congr (by simp [TypedIn,typing,basis,contextual,Basis.withType])

def MatchesSource (q : Problem) (e : Expr) (i : Option Var) (σ : Assignment) (t : Ty) (uses : List Demand) (p : Receipt) :=
  TypedIn q e i σ t uses ∧ Value (table q σ) e t p ∧ p.operands = operands uses

theorem expression_marks (form : Term allowed e) (ctx : Context allowed q) (b : Slot q i)
    (ok : Parser.Reads (expression e i) q v z) (delta : z.constraints.toList = q.constraints.toList ++ cs)
    (m : Model z.store σ) :
    ∃ p, MatchesSource q e i σ (σ v) (demands σ cs) p ∧ Wrote q z σ p := by
  have gen := generates form ctx b
  unfold Parser.Reads at ok
  rw [ok] at gen
  obtain ⟨rs,g⟩ := gen
  cases List.append_cancel_left (g.state.checks.symm.trans delta)
  obtain ⟨p,h,w⟩ := (reader (plan := Conversions.DiscoveryRules.ordinary allowed) form (Conversions.DiscoveryRules.legacy ctx) b ok).paints σ m
  exact ⟨p,⟨g.sound σ m,h,w.operands delta⟩,w⟩

theorem realization (form : Term allowed e) (ctx : Context allowed q) (b : Slot q i)
    (m : Model q.store σ) (source : MatchesSource q e i σ t ds p) :
    ∃ v z cs τ, Parser.Reads (expression e i) q v z ∧ Model z.store τ ∧ AgreesOn q.store.size σ τ ∧
      τ v = t ∧ z.constraints.toList = q.constraints.toList ++ cs ∧ demands τ cs = ds ∧ Wrote q z τ p := by
  have gen := generates form ctx b
  cases eq : expression e i q with
  | error err z =>
    rw [eq] at gen
    exact (gen σ t ds m source.1).elim
  | ok v z =>
    rw [eq] at gen
    obtain ⟨cs,g⟩ := gen
    obtain ⟨τ,n,move,value,uses⟩ := g.complete σ t ds m source.1
    change τ v = t at value
    obtain ⟨out,ann,wrote⟩ := (reader (plan := Conversions.DiscoveryRules.ordinary allowed) form (Conversions.DiscoveryRules.legacy ctx) b eq).paints τ n
    have eq_ : table q τ = table q σ := congrArg World.procedures (ctx.captures σ τ move)
    rw [value,eq_] at ann
    have operands_ : out.operands = p.operands := by rw [wrote.operands g.state.checks,uses,source.2.2]
    have same := (ann.same source.2.1).same True.intro operands_
    exact ⟨v,z,cs,τ,eq,n,move,value,g.state.checks,uses,same ▸ wrote⟩

end ViveProofs.Inference.Bodies.Occurrences
