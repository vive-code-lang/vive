-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Erasure

/-! Given one lexical typing of the source, a discovery model
    recovers a derivation on the same paths. Scope membership
    and loop depth determine transfer and label validity. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

theorem restoring (shape : Shared allowed a) : Restores allowed a := by
  induction shape with
  | ret term =>
    intro c w stop z ds lang hs ty v ns step cfg same map model
    cases step
    cases model with
    | ret m =>
      obtain ⟨_,t⟩ := (value (path := c.path) term map).mpr m
      exact ⟨_,_,.ret t,same,rfl,rfl⟩
  | binding term _ =>
    intro c w stop z ds lang hs ty v ns step cfg same map model
    cases step with
    | binding _ note fresh_ =>
      cases model with
      | bind m eq =>
        obtain ⟨_,t⟩ := (value (path := c.path) term map).mpr m
        have val := accept (cfg ▸ note) eq
        rw [←cfg] at val
        exact ⟨_,_,.binding t val (by rw [same.1]; exact fresh_),same.install ..,rfl,install_locals ..⟩
  | assignment impossible _ => exact impossible.elim
  | transfer =>
    intro c w stop z ds lang hs ty v ns step cfg same map model
    cases model
    cases step with
    | transfer lt => exact ⟨_,_,.transfer (by rw [same.2.2]; exact lt),same,rfl,rfl⟩
  | branch term _ _ yes no =>
    intro c w stop z ds lang hs ty v ns step cfg same map model
    cases step with
    | branch _ y n =>
      cases model with
      | branch m a b =>
        obtain ⟨_,cond⟩ := (value (path := c.path) term map).mpr m
        obtain ⟨_,_,left,_⟩ := restore_list y cfg (fun x h => yes x (Array.mem_toList.mp h)) same.inner map.inner a
        obtain ⟨_,_,right,_⟩ := restore_list n cfg (fun x h => no x (Array.mem_toList.mp h)) same.inner map.inner b
        exact ⟨_,_,.branch cond left right,same,rfl,rfl⟩
  | loop term _ body =>
    intro c w stop z ds lang hs ty v ns step cfg same map model
    cases step with
    | loop _ b =>
      cases model with
      | loop m r =>
        obtain ⟨_,cond⟩ := (value (path := c.path) term map.deeper).mpr m
        obtain ⟨_,_,block,_⟩ := restore_list b cfg (fun x h => body x (Array.mem_toList.mp h)) same.deeper.inner map.deeper.inner r
        exact ⟨_,_,.loop cond block,same,rfl,rfl⟩
  | count term _ body =>
    intro c w stop z ds lang hs ty v ns step cfg same map model
    cases step with
    | count _ b =>
      cases model with
      | count m r =>
        obtain ⟨_,cond⟩ := (value (path := c.path) term map).mpr m
        change Discovery.Block _ _ _ (Discovery.bindName (Blocks.enterScope (Blocks.enterLoop v)).locals _ _) _ _ at r
        rw [←install_locals _ _ _ true] at r
        obtain ⟨_,_,block,_⟩ := restore_list b cfg (fun x h => body x (Array.mem_toList.mp h))
          (same.deeper.inner.install _ _ _ true) map.deeper.inner.install r
        exact ⟨_,_,.count cond block,same,rfl,rfl⟩

theorem restore_step (h : Blocks.Step c w a stop z ds) (config : c.env = lang.calls.env)
    (shape : Shared allowed a) (same : SameKeys w v) (map : Resolves allowed hs v)
    (model : Discovery.Step lang hs ty v.locals a ns) :
    ∃ u uses, Blocks.Step {c with result := ty} v a stop u uses ∧ Corresponds z v u ns :=
  restoring shape h config same map model

theorem restore_block (h : Blocks.Block c w xs stop z ds) (config : c.env = lang.calls.env)
    (shape : Script allowed xs) (same : SameKeys w v) (map : Resolves allowed hs v)
    (model : Discovery.Block lang hs ty v.locals xs ns) :
    ∃ u uses, Blocks.Block {c with result := ty} v xs stop u uses ∧ Corresponds z v u ns :=
  restore_list h config (fun _ mem => restoring (shape _ mem)) same map model

end ViveProofs.Inference.Bodies.Declarations
