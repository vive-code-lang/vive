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

private abbrev Signature := Nat × Value × List (Edge × Value)

/-- Canonicalize an incoming column without expanding its common value on
    every edge. A change of default traverses the edge list only when at
    least half of its entries already have explicit overrides. -/
private def incomingSignature (p : Parameter) (aliases : Substitution) (pc : Nat) :
    Signature × Option Value := Id.run do
  if p.arity ≤ 2 then
    let values := p.inputs.map aliases.resolve
    let rows := p.edges.zip values
    return ((pc,.vacant,rows),p.value.commonIncoming? values)
  let base := aliases.resolve p.common
  let mut freq : Std.HashMap Value Nat := {}
  let mut edits := []
  for (e,raw) in p.overrides.toList do
    let v := aliases.resolve raw
    if v != base then
      edits := (e,v) :: edits
      freq := freq.alter v fun k => some (k.getD 0 + 1)
  freq := freq.insert base (p.arity-edits.length)
  let nonself := freq.toList.filter fun (v,k) => v != p.value && k != 0
  let common := if let [(one,_)] := nonself then some one else none
  if common.isSome then return ((pc,base,[]),common)
  let defaultValue := freq.toList.foldl (fun best next =>
    if next.2 > best.2 || (next.2 == best.2 && compare next.1 best.1 == .lt) then next else best) (base,0)
  if defaultValue.1 != base then
    edits := p.edges.filterMap fun e =>
      let v := aliases.resolve (p.onEdge e)
      if v == defaultValue.1 then none else some (e,v)
  return ((pc,defaultValue.1,edits.mergeSort (fun a b => compare a.1 b.1 != .gt)),none)

/-- Wake the parameters using a merged value and keep a source-order leader
    for each equal, edge-labelled incoming column. -/
def Substitution.simplify (initial : Substitution) (parameters : Array Parameter) : Substitution := Id.run do
  if parameters.isEmpty then return initial
  let mut aliases := initial
  let mut users : Std.HashMap Value (List Nat) := {}
  let mut leaders : Std.HashMap Signature Nat := {}
  let mut pending : Std.TreeSet Nat := {}
  for (p,i) in parameters.toList.zipIdx do
    pending := pending.insert i
    for v in p.inputs do
      users := users.alter (aliases.resolve v) fun us => some (i :: us.getD [])
  while true do
    let some i := pending.min? | break
    pending := pending.erase i
    let p := parameters[i]!
    if aliases.contains p.value then continue
    let .param pc _ := p.value | continue
    let (key,common) := incomingSignature p aliases pc
    let (loser,winner) ← match common with
      | some v => pure (p.value,v)
      | none => do
        if let some j := leaders[key]? then
          let other := parameters[j]!
          if i != j && !aliases.contains other.value && (incomingSignature other aliases pc).1 == key then
            if j < i then pure (p.value,other.value) else
              leaders := leaders.insert key i
              pure (other.value,p.value)
          else
            leaders := leaders.insert key i
            continue
        else
          leaders := leaders.insert key i
          continue
    aliases := aliases.insert loser winner
    let waiting := users.getD loser []
    users := users.erase loser
    users := users.alter winner fun us => some (waiting ++ us.getD [])
    for j in waiting do pending := pending.insert j
  return aliases.map fun _ v => aliases.resolve v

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
