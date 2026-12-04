-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.Sequence
import ViveProofs.Inference.Bodies.Occurrences.Statements.Returns
import ViveProofs.Inference.Bodies.Occurrences.Statements.Binding
import ViveProofs.Inference.Bodies.Occurrences.Statements.Assignment
import ViveProofs.Inference.Bodies.Occurrences.Statements.While
import ViveProofs.Inference.Bodies.Occurrences.Statements.Branch
import ViveProofs.Inference.Bodies.Occurrences.Statements.Count

/-! The compiler records the lexical occurrence receipts
    of a whole source block, with all its binding types
    and stored expressions, in every resulting model. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

theorem good (form : Blocks.Form plan.allowed env st) : Good plan env st := by
  induction form with
  | ret expr => exact ⟨.ret expr,returns expr⟩
  | binding e note_ => exact ⟨.binding e note_,binding e note_⟩
  | assignment no e => exact ⟨.assignment no e,replacement no e⟩
  | branch t l r a b => exact ⟨.branch t l r,branch t (block a) (block b)⟩
  | loop t b ih => exact ⟨.loop t b,loop t (block ih)⟩
  | count t b ih => exact ⟨.count t b,count t (block ih)⟩
  | transfer => exact ⟨.transfer,transfer⟩

theorem all (forms : Blocks.Forms plan.allowed env xs) : Block plan env xs :=
  block (fun a h => good (forms a h))

theorem observes (forms : Blocks.Forms allowed q.env xs) (ctx : Blocks.Entry allowed q)
    (ok : Parser.Reads (statements xs top) q stop z) (delta : z.constraints.toList = q.constraints.toList ++ cs)
    (m : Model z.store σ) :
    Blocks.Block (Blocks.config q) (world q σ) xs.toList stop (world z σ) (demands σ cs) ∧
      ∃ p, Script (table q σ) q.result xs.toList p ∧ p.operands = operands (demands σ cs) ∧ Wrote q z σ p := by
  have g := Blocks.generates (top := top) forms ctx
  unfold Blocks.Tracks at g
  rw [Blocks.observe_ok ok] at g
  obtain ⟨_,g⟩ := g
  cases List.append_cancel_left (g.state.checks.symm.trans delta)
  obtain ⟨p,v,r⟩ := (all (plan := Conversions.DiscoveryRules.ordinary allowed) forms (Conversions.DiscoveryRules.scriptEntry ctx) rfl ok).writes σ m
  exact ⟨g.sound σ m,p,v,r.operands delta,r⟩

theorem realizes (forms : Blocks.Forms allowed q.env xs) (ctx : Blocks.Entry allowed q)
    (model : Model q.store σ) (source : Blocks.Block (Blocks.config q) (world q σ) xs.toList stop out ds)
    (record_ : Script (table q σ) q.result xs.toList p) (uses : p.operands = operands ds) (top : Bool) :
    ∃ z cs τ, Parser.Reads (statements xs top) q stop z ∧ Model z.store τ ∧ AgreesOn q.store.size σ τ ∧
      world z τ = out ∧ z.constraints.toList = q.constraints.toList ++ cs ∧ demands τ cs = ds ∧ Wrote q z τ p := by
  have gen := Blocks.generates (top := top) forms ctx
  unfold Blocks.Tracks at gen
  cases eq : statements xs top q with
  | error err z =>
    rw [Blocks.observe_error eq] at gen
    exact (gen σ (stop,out) ds model source).elim
  | ok v z =>
    rw [Blocks.observe_ok eq] at gen
    obtain ⟨cs,g⟩ := gen
    obtain ⟨τ,m,same,answer,d⟩ := g.complete σ (stop,out) ds model source
    obtain ⟨eq_,val⟩ := Prod.mk.inj answer
    cases eq_
    obtain ⟨u,s,wrote⟩ := (all (plan := Conversions.DiscoveryRules.ordinary allowed) forms (Conversions.DiscoveryRules.scriptEntry ctx) rfl eq).writes τ m
    have tbl : table q τ = table q σ := congrArg World.procedures (ctx.context.captures σ τ same)
    rw [tbl] at s
    have a : u.operands = p.operands := by rw [wrote.operands g.state.checks,d,uses]
    exact ⟨z,cs,τ,eq,m,same,val,g.state.checks,d,((s.agreement record_).same True.intro a) ▸ wrote⟩

end ViveProofs.Inference.Bodies.Occurrences.Statements
