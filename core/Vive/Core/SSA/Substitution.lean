-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR

namespace Vive.Core.SSA

abbrev Substitution := Std.HashMap Value Value

partial def Substitution.resolve (aliases : Substitution) (v : Value) : Value :=
  match aliases[v]? with
  | some other => aliases.resolve other
  | none => v

/-- The common incoming definition, ignoring a parameter's own backedges. -/
def Value.commonIncoming? (self : Value) (values : List Value) : Option Value := do
  let first ← values.find? (· != self)
  guard <| values.all fun v => v == self || v == first
  return first

/-- Fold trivial loop parameters, then share parameters with exactly the same
    ordered operands at the same block. Success and refusal remain distinct. -/
def Substitution.simplify (initial : Substitution) (parameters : Array Parameter) : Substitution := Id.run do
  let mut aliases := initial
  for _ in [:parameters.size+1] do
    let size := aliases.size
    let mut leaders : Std.HashMap (Nat × List Value) Value := {}
    for p in parameters do
      if aliases.contains p.value then continue
      let .param pc _ := p.value | continue
      let values := p.incoming.map (aliases.resolve ·.2)
      match p.value.commonIncoming? values with
      | some v => aliases := aliases.insert p.value v
      | none =>
        if let some other := leaders[(pc,values)]? then aliases := aliases.insert p.value other
        else leaders := leaders.insert (pc,values) p.value
    if aliases.size == size then break
  return aliases

/-- A retained formal returns its incoming value on either ordinary edge.
    Rename those results and any resulting trivial block parameters without
    rebuilding predecessors, definitions or the executable frame. -/
def Graph.retainedValues (g : Graph) (retained : String → List Nat) : Substitution := Id.run do
  let mut aliases : Substitution := {}
  for site in g.sites do
    let .step (.call callee _ args _) .. := site.instruction | continue
    for position in retained callee do
      if let some (.value _ (some input) yes no) := args[position]? then
        for result in [yes,no] do
          if let some v@(.result ..) := result then
            if v != input then aliases := aliases.insert v input
  return if aliases.isEmpty then aliases else aliases.simplify g.parameters

end Vive.Core.SSA
