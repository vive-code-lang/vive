-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs

open Lean Elab Command

/- A certificate reader can carry proofs inside a definition. Start from every
   declaration owned by the spec modules, including private and generated
   helpers, and follow their kernel dependencies across module boundaries. -/
run_cmd
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut state : CollectAxioms.State := {}
  let mut modules := #[]
  let mut declarations := 0
  let mut theorems := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`ViveProofs).isPrefixOf name do continue
    modules := modules.push (name.toString (escape := false))
    for decl in data.constants do
      -- The code generator adds unsafe runtime implementations to the module.
      let fromSource := (declRangeExt.find? env decl.name).isSome
      if decl.isUnsafe then
        if fromSource then throwError "unsafe specification declaration {decl.name}"
        continue
      declarations := declarations + 1
      if decl.isTheorem && fromSource then
        theorems := theorems.push decl.name.toString
      let (_, next) := ((CollectAxioms.collect decl.name).run env).run state
      state := next
      for dep in state.axioms do
        unless allowed.contains dep do
          throwError "{decl.name} depends on unexpected axiom {dep}"
  if theorems.isEmpty then throwError "no specification theorems imported"
  let report := Json.mkObj [
    ("modules", toJson modules),
    ("declarations", toJson declarations),
    ("theorems", toJson theorems),
    ("transitive_axioms", toJson (state.axioms.map fun dep => dep.toString))]
  IO.println report.compress
