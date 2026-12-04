-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Annotations.Project
import ViveProofs.Inference.Bodies.Occurrences.Rows.Rules

/-! The selected lexical worlds are exactly the final
    solver models projected onto their signatures.
    Each row's model report belongs to its own
    locally selected source derivation. -/
namespace ViveProofs.Inference.Bodies.Conversions.Annotations
open Vive.Surface Vive.Surface.Elaboration Unification

open Occurrences.Rows (family family_eq Labels prepared emitted emitted_eq Rules)
open Headers (Schema specification)
open DiscoveryRules (Plain)

def rules (s : Schema) (ws : Array Work) : Rules := ⟨s.env,typing s ws,At s ws⟩

theorem model_iff (src : Plain (specification ws env ts) ws) (run : Setup.Computes ws env ext ts rows out) :
    (rules (specification ws env ts) ws).Models ws rows out := by
  let s := specification ws env ts
  obtain ⟨c,q,prep,load,solve⟩ := run
  obtain ⟨mid,read,close_⟩ := (Group.stages ..).mp solve
  have ins := Setup.installation (Headers.prepared prep).catalog load
  have fresh_ := Setup.fresh prep ins
  have basis := DiscoveryRules.conservative prep src load
  have start_ := DiscoveryRules.installed prep src load
  have ctx := Groups.start prep ins rfl start_
  obtain ⟨built,_⟩ := Groups.assessed prep ins rfl start_ read
  unfold Groups.Builds at built
  change ws.mapM infer q = .ok rows mid at read
  rw [read] at built
  obtain ⟨cs,hs,issuance⟩ := built
  have solved := Persistence.solve_keeps.success close_
  have sig := solved.signatures.trans issuance.move.signatures
  have prior : Inference.Alternatives q (world q) = Setup.Environments s (Setup.Known q) := Setup.alternatives prep ins rfl
  have eq : family out = world q := by
    rw [family_eq sig]
    funext σ
    unfold family
    rw [Setup.installed_world ins,Setup.clean (Setup.blank prep)]
  refine ⟨(solved.env.trans issuance.move.env).trans (Setup.environment prep ins),?_,?_⟩
  · have seen := Groups.typed issuance ctx.inputs.captures fresh_ close_
    rw [prior] at seen
    have view_ : typing s ws = Inference.Alternatives out (world q) := (seen.trans (Groups.typed_eq basis)).symm
    intro v
    rw [eq]
    exact (congrFun view_ v).to_iff
  · intro σ m
    have model_ := ((Groups.forests issuance fresh_ close_).models σ).mp m
    have val := issuance.chosen fresh_.noHints model_
    rw [prior] at val
    change resolved (Setup.Environments s (Setup.Known q)) (Groups.script s ws) (world q σ) () (demands σ cs) at val
    rw [Groups.resolved_eq basis] at val
    have labels : Labels q ws.toList := fun w h =>
      (Occurrences.Rows.prepared prep src.1.distinct.unique (Array.mem_toList.mp h)).after ins.signatures
    have r := recorded read ctx (Groups.shapes prep ins start_) labels model_.1 issuance.move.checks
    rw [eq,emitted_eq sig]
    exact align r val

theorem reports (src : Plain (specification ws env ts) ws) (run : Setup.Computes ws env ext ts rows out) :
    ViveProofs.Surface.Rewrite.Paired ((rules (specification ws env ts) ws).Faithful out) ws rows :=
  (model_iff src run).faithful (fun v m a b => agreement (DiscoveryRules.sound src run).2.2 v m a b)

end ViveProofs.Inference.Bodies.Conversions.Annotations
