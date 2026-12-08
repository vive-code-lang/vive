-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Resolution

namespace Vive.Core.SSA

/-- Wake the parameters using a merged value and keep a source-order leader
    for each equal, edge-labelled incoming column. -/
def Substitution.sweep (initial : Substitution) (ps : Array Parameter) : Tracked initial ps := Id.run do
  let mut aliases := Tracked.start initial ps
  let mut users : Std.HashMap Value (List (Fin ps.size)) := {}
  let mut leaders : Std.HashMap Parameter.Column (Fin ps.size) := {}
  let mut pending : Std.TreeSet (Fin ps.size) := {}
  -- Untouched parameters are already queued in ascending order. Revisit
  -- earlier parameters before advancing to the next one.
  let mut next := 0
  while true do
    let i : Fin ps.size ← match pending.min? with
      | some i => pure i
      | none => if h : next < ps.size then pure ⟨next,h⟩ else break
    let first := i.val == next
    if first then next := next + 1 else pending := pending.erase i
    let p := ps[i.val]
    if aliases.val.contains p.value then continue
    let .param .. := p.value | continue
    let norm := aliases.val.resolve
    have prior : ∀ k, Derives initial ps k (norm k) := aliases.property.resolve
    have here : p ∈ ps := Array.getElem_mem i.isLt
    let change : Edit initial ps ← match hit : p.uniform? norm with
      | some v => pure (⟨(p.value,v),.uniform here norm prior hit⟩ : Edit initial ps)
      | none => do
        -- Only a surviving, nonuniform column may need another visit,
        -- and only its current parameter inputs can be substituted.
        if first then
          for v in p.inputs do
            let current := norm v
            if current matches .param .. then
              users := users.alter current fun us => some (i :: us.getD [])
        let key := p.column norm
        if let some j := leaders[key]? then
          let other := ps[j.val]
          if matched : i != j && !aliases.val.contains other.value && other.column norm == key then
            have eq : other.column norm = p.column norm := eq_of_beq (Bool.and_eq_true_iff.mp matched).2
            have prev : other ∈ ps := Array.getElem_mem j.isLt
            if j < i then pure (⟨(p.value,other.value),.merge here prev norm prior eq.symm⟩ : Edit initial ps) else
              leaders := leaders.insert key i
              pure (⟨(other.value,p.value),.merge prev here norm prior eq⟩ : Edit initial ps)
          else
            leaders := leaders.insert key i
            continue
        else
          leaders := leaders.insert key i
          continue
    let (loser,winner) := change.val
    aliases := aliases.apply change
    if let some waiting := users[loser]? then
      users := users.erase loser
      if winner matches .param .. then
        users := users.alter winner fun us => some (waiting ++ us.getD [])
      for j in waiting do pending := pending.insert j
  return aliases

def Substitution.simplify (initial : Substitution) (parameters : Array Parameter) : Substitution :=
  if parameters.isEmpty then initial else
    let aliases := (initial.sweep parameters).val
    aliases.map fun _ v => aliases.resolve v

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
