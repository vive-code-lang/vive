-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Resolution
import Std.Data.TreeSet.Basic

namespace Vive.Core.SSA

/-- Wake the parameters using a merged value and keep a source-order leader
    for each equal, edge-labelled incoming column. -/
def Substitution.sweep (initial : Substitution) (ps : Array Parameter) : Tracked initial ps := Id.run do
  let seeded := !initial.isEmpty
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
    let norm := fun v : Value => if seeded then aliases.val.resolve v else aliases.val.resolveParameter v
    have prior (v) : Derives initial ps v (norm v) := by
      dsimp only [norm]
      split
      · exact aliases.property.resolve v
      exact aliases.property.resolveParameter v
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
        let (priorLeader,updated) := leaders.getThenInsertIfNew? key i
        leaders := updated
        let some j := priorLeader | continue
        if i == j then continue
        let other := ps[j.val]
        if matched : !aliases.val.contains other.value && other.column norm == key then
          have eq : other.column norm = p.column norm := eq_of_beq (Bool.and_eq_true_iff.mp matched).2
          have prev : other ∈ ps := Array.getElem_mem j.isLt
          if j < i then pure (⟨(p.value,other.value),.merge here prev norm prior eq.symm⟩ : Edit initial ps) else
            leaders := leaders.insert key i
            pure (⟨(other.value,p.value),.merge prev here norm prior eq⟩ : Edit initial ps)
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
  if parameters.isEmpty then initial else (initial.sweep parameters).compress.val

end Vive.Core.SSA
