-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR
import Vive.Core.SSA.Substitution

namespace Vive.Core.SSA

private def retainBinding (aliases : Substitution) (arg : Option Binding) : Substitution := Id.run do
  let some (.value _ (some input) yes no) := arg | return aliases
  let mut aliases := aliases
  for result in [yes,no] do
    if let some v@(.result ..) := result then
      if v != input then aliases := aliases.insert v input
  return aliases

private abbrev retainActuals (aliases : Substitution) (args : List Binding) (kept : List Nat) :=
  kept.foldl (fun m i => retainBinding m args[i]?) aliases

private def indexedActuals (aliases : Substitution) (args : List Binding) (kept : List Nat) :=
  match kept with
  | [] => aliases
  | [i] => retainBinding aliases args[i]?
  | _::_::_ =>
    let slots := args.toArray
    kept.foldl (fun m i => retainBinding m slots[i]?) aliases

@[csimp] private theorem retainActuals_eq : retainActuals = indexedActuals := by
  funext aliases args kept
  match kept with
  | [] | [_] => rfl
  | _::_::_ => simp [retainActuals,indexedActuals]

/-- A retained formal returns its incoming value on either ordinary edge.
    Rename those results and any resulting trivial block parameters without
    rebuilding predecessors, definitions or the executable frame. -/
def Graph.retainedValues (g : Graph) (retained : String → List Nat) : Substitution := Id.run do
  let mut aliases : Substitution := {}
  for site in g.sites do
    let .step (.call callee _ args _) .. := site.instruction | continue
    aliases := retainActuals aliases args (retained callee)
  return if aliases.isEmpty then aliases else aliases.simplify g.parameters

end Vive.Core.SSA
