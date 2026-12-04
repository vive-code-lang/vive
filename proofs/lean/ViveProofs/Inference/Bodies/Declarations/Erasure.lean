-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Control

/-! The worklist equations retain the lexical types of an
    ordinary derivation in each arm and loop body. Loop
    conditions use the parent bindings and count indices
    use the endpoint type. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

theorem erasing (shape : Shared allowed a) : Erases allowed a := by
  induction shape
  case ret term =>
    intro c w b z ds lang hs step cfg map
    cases step with
    | ret val => exact ⟨rfl,.ret ((value term map).mp ⟨_,val⟩)⟩
  case binding term _ =>
    intro c w b z ds lang hs step cfg map
    cases step with
    | binding val note _ =>
      rw [install_locals]
      exact ⟨rfl,.bind ((value term map).mp ⟨_,val⟩) (annotated (cfg ▸ note))⟩
  case assignment impossible _ => exact impossible.elim
  case transfer =>
    intro c w b z ds lang hs step cfg map
    cases step; exact ⟨rfl,.transfer⟩
  case branch term _ _ yes no =>
    intro c w b z ds lang hs step cfg map
    cases step with
    | branch cond y n =>
      have test := (value term map).mp ⟨_,cond⟩
      have left := erase_list y cfg (fun x m => yes x (Array.mem_toList.mp m)) map.inner
      have right := erase_list n cfg (fun x m => no x (Array.mem_toList.mp m)) map.inner
      exact ⟨rfl,.branch test left.2 right.2⟩
  case loop term _ body =>
    intro c w b z ds lang hs step cfg map
    cases step with
    | loop cond block =>
      have test := (value term map.deeper).mp ⟨_,cond⟩
      have inner := erase_list block cfg (fun x m => body x (Array.mem_toList.mp m)) map.deeper.inner
      exact ⟨rfl,.loop test inner.2⟩
  case count term _ body =>
    intro c w b z ds lang hs step cfg map
    cases step with
    | count cond block =>
      have test := (value term map).mp ⟨_,cond⟩
      have inner := (erase_list block cfg (fun x m => body x (Array.mem_toList.mp m)) map.deeper.inner.install).2
      rw [install_locals] at inner
      exact ⟨rfl,.count test inner⟩

theorem erase_step (h : Blocks.Step c w a stop z ds) (config : c.env = lang.calls.env)
    (shape : Shared allowed a) (map : Resolves allowed hs w) :
    z.procedures = w.procedures ∧ Discovery.Step lang hs c.result w.locals a z.locals :=
  erasing shape h config map

theorem erase_block (h : Blocks.Block c w xs stop z ds) (config : c.env = lang.calls.env)
    (shape : Script allowed xs) (map : Resolves allowed hs w) :
    z.procedures = w.procedures ∧ Discovery.Block lang hs c.result w.locals xs z.locals :=
  erase_list h config (fun _ mem => erasing (shape _ mem)) map

end ViveProofs.Inference.Bodies.Declarations

