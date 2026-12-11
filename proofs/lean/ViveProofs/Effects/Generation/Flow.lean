-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Apply
import Lean.Meta.Tactic.Simp.RegisterCommand
import Vive.Surface.Elaboration.Problem
import ViveProofs.Effects.Generation.Relations

namespace ViveProofs.Effects.Generation

open Vive.Surface

/-- A solver error rules out every successful read. -/
theorem Relates.atSite : Relates r (Elaboration.atSite (α := α) site code msg) :=
  ⟨fun bad => by cases bad⟩

/-- The same failure precludes entry to the continuation. -/
theorem Relates.reject {f : α → Elaboration.Solve β} :
    Relates r (Elaboration.atSite site code msg >>= f) :=
  ⟨fun bad => by cases bad⟩

register_simp_attr effect_steps

open Lean Elab Tactic in
/-- Select the law for the outer action. Each invariant supplies its own bind
    law. A rejected read needs no facts about the unreachable continuation. -/
scoped elab "flow_control " bindLaw:ident : tactic => withMainContext do
  let target ← Meta.whnfR (← getMainTarget)
  if target.isForall then return ← evalTactic (← `(tactic| intro))
  unless target.isAppOf ``Relates do failure
  let action := target.appArg!.headBeta
  let some name := action.getAppFn.constName? | failure
  let applyLaw (rule : Name) := liftMetaTactic fun g => Meta.withReducible do
    g.apply (← Meta.mkConstWithFreshMVarLevels rule)
  match name with
  | ``Elaboration.atSite => applyLaw ``Relates.atSite
  | ``Bind.bind =>
    let source := (action.getRevArg! 1).headBeta
    if source.isAppOf ``Elaboration.atSite then applyLaw ``Relates.reject
    else applyLaw (← resolveGlobalConstNoOverload bindLaw)
  | ``Pure.pure => applyLaw ``Relates.pure
  | ``MonadState.get => applyLaw ``Relates.get
  | ``liftM => applyLaw ``Relates.lift
  | ``ite => applyLaw ``Relates.choose
  | ``dite => applyLaw ``Relates.dependent
  | ``Functor.discard => applyLaw ``Relates.discard
  | ``Functor.map => applyLaw ``Relates.map
  | ``Array.foldlM => applyLaw ``Relates.array_fold
  | ``Array.mapM => applyLaw ``Relates.array_mapM
  | ``ForIn'.forIn' => applyLaw ``Relates.array_for'
  | ``ForIn.forIn => applyLaw ``Relates.array_for <|> applyLaw ``Relates.list_for
  | _ => failure

/-- Use domain-specific facts about state updates before exposing their effects. -/
scoped macro "flow_local" : tactic => `(tactic|
  first
    | (simp only [effect_steps]; done)
    | with_reducible apply Relates.modify
    | with_reducible apply Relates.modifyGet
    | (simp only [*]; done)
    | with_reducible apply_assumption (config := { exfalso := false })
    | simp only
    | split)

scoped macro "flow_step " law:ident : tactic => `(tactic| first | flow_control $law | flow_local)

end ViveProofs.Effects.Generation
