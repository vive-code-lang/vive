import Lean
import Colang

/- Audit the transitive assumptions of the public Colang theorems in the built
   environment. This includes private helper proofs used by those theorems. -/
open Lean Elab Command

run_cmd
  let env ← getEnv
  let proofs := env.constants.toList.filterMap fun (n, c) =>
    if (`Colang).isPrefixOf n && c.isTheorem then some n else none
  if proofs.isEmpty then throwError "no Colang theorems imported"
  let (_, state) := ((proofs.forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for a in state.axioms do
    unless allowed.contains a do throwError "unexpected theorem dependency: {a}"
  logInfo m!"{proofs.length} public theorem declarations checked; axioms: {state.axioms}"
