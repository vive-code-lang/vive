-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Language

/-! The source relation for ordinary procedures is
    the specialization whose call heads have no
    conversion target. This lets both languages use
    one proof of the replacement worklist. -/
namespace ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev noTargets : Targets := fun _ => none

def ordinary (heads_ : Token → Prop) : Heads := ⟨heads_,noTargets⟩

theorem legacy (h : Bodies.Context permit q) : Input (ordinary permit) q :=
  ⟨⟨h.ready,h.allocated,fun n x => h.calls n x.1⟩,fun _ _ _ wrong => by cases wrong⟩

theorem scriptEntry (h : Blocks.Entry permit q) : Scripts.Entry (ordinary permit) q :=
  ⟨legacy h.context,h.result,h.settled⟩

theorem groupEntry (h : Group.ReadyGroup permit q) : Groups.Entry (ordinary permit) q := ⟨legacy h.inputs,h.empty⟩

mutual
  theorem lift_value (s : Bodies.Typed p w e t ds) : Value noTargets p w e t [] ds :=
    match s with
    | .literal => .literal
    | .boolean => .boolean
    | .local eq => .local eq
    | .unary op a rule => .unary op (lift_value a) rule
    | .binary op a b rule => .binary op (lift_value a) (lift_value b) rule
    | .predicate op a b rule => .predicate op (lift_value a) (lift_value b) rule
    | .procedure sig args => .call rfl sig (lift_arguments args)

  theorem lift_arguments (s : Args p w xs ts ds) : Arguments noTargets p w xs ts [] ds :=
    match s with
    | .nil => .nil
    | .cons a b => .cons (lift_value a) (lift_arguments b)
end

mutual
  theorem lower_value (s : Value noTargets p w e t hs ds) : Bodies.Typed p w e t ds :=
    match s with
    | .literal => .literal
    | .boolean => .boolean
    | .local eq => .local eq
    | .unary op a rule => .unary op (lower_value a) rule
    | .binary op a b rule => .binary op (lower_value a) (lower_value b) rule
    | .predicate op a b rule => .predicate op (lower_value a) (lower_value b) rule
    | .call _ sig args => .procedure sig (lower_arguments args)
    | .convert bad _ => by cases bad

  theorem lower_arguments (s : Arguments noTargets p w xs ts hs ds) : Args p w xs ts ds :=
    match s with
    | .nil => .nil
    | .cons a b => .cons (lower_value a) (lower_arguments b)
end

mutual
  theorem lift_step (h : Blocks.Step c w s stop v ds) : Scripts.Step noTargets c w s stop v [] ds :=
    match h with
    | .ret a => .ret (lift_value a)
    | .binding a n new_ => .binding (lift_value a) n new_
    | .assignment eq m v => .assignment eq m (lift_value v)
    | .branch a x y => .branch (lift_value a) (lift_block x) (lift_block y)
    | .loop a x => .loop (lift_value a) (lift_block x)
    | .count a x => .count (lift_value a) (lift_block x)
    | .transfer b => .transfer b

  theorem lift_block (h : Blocks.Block c w xs stop v ds) : Scripts.Block noTargets c w xs stop v [] ds :=
    match h with
    | .empty => .empty
    | .done a => .done (lift_step a)
    | .next a xs => .next (lift_step a) (lift_block xs)
end

mutual
  theorem lower_step (h : Scripts.Step noTargets c w s stop v hs ds) : Blocks.Step c w s stop v ds :=
    match h with
    | .ret a => .ret (lower_value a)
    | .binding a n new_ => .binding (lower_value a) n new_
    | .assignment eq m v => .assignment eq m (lower_value v)
    | .branch a x y => .branch (lower_value a) (lower_block x) (lower_block y)
    | .loop a x => .loop (lower_value a) (lower_block x)
    | .count a x => .count (lower_value a) (lower_block x)
    | .transfer b => .transfer b

  theorem lower_block (h : Scripts.Block noTargets c w xs stop v hs ds) : Blocks.Block c w xs stop v ds :=
    match h with
    | .empty => .empty
    | .done a => .done (lower_step a)
    | .next a xs => .next (lower_step a) (lower_block xs)
end

theorem procedure : (∃ hs, Groups.Procedure noTargets env binder w table hs ds) ↔ Group.Procedure env binder w table ds := by
  constructor
  · rintro ⟨_,f,xs,seen,shape,v,params,u,b⟩
    exact ⟨f,xs,seen,shape,v,params,u,lower_block b⟩
  · rintro ⟨f,xs,seen,shape,v,params,u,b⟩
    exact ⟨[],f,xs,seen,shape,v,params,u,lift_block b⟩

end ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
