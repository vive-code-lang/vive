-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Resolution
import Std.Data.TreeSet.Basic

namespace Vive.Core.SSA

/-- Index a wide join by the sum of edge hashes times normalized value hashes.
    All parameters at a block share their edges. Count the default everywhere,
    then replace its contribution on the exceptional edges. -/
@[inline] private def bucket (p : Parameter) (norm : Value → Value) (recent : Option (Nat × UInt64)) :
    UInt64 × Option (Nat × UInt64) :=
  let pc := p.block
  if p.arity ≤ 2 then
    (p.inputs.foldl (fun acc v => mixHash acc (hash (norm v))) (hash pc),recent)
  else
    let cache := (recent.filter (·.1 == pc)).getD (pc,p.edges.foldl (fun acc e => acc + hash e) 0)
    let common := hash (norm p.common)
    let code := p.overrides.fold (init:=common * cache.2) fun acc e v =>
      acc + (hash (norm v) - common) * hash e
    (mixHash (hash pc) code,some cache)

/-- Wake the parameters using a merged value and keep a source-order leader
    for each equal, edge-labelled incoming column. -/
def Substitution.sweep (initial : Substitution) (ps : Array Parameter) : Tracked initial ps := Id.run do
  let seeded := !initial.isEmpty
  let mut aliases := Tracked.start initial ps
  let mut users : Std.HashMap Value (List (Fin ps.size)) := {}
  let mut lastWeight : Option (Nat × UInt64) := none
  let mut leaders : Std.HashMap UInt64 (List (Fin ps.size)) := {}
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
        let (key,cache) := bucket p norm lastWeight
        lastWeight := cache
        let (priorLeaders,updated) := leaders.getThenInsertIfNew? key [i]
        leaders := updated
        let js := priorLeaders.getD []
        -- A bucket can contain collisions and stale leaders after substitution.
        let edit? : Option (Edit initial ps) := js.findSome? fun (j : Fin ps.size) =>
          if i == j || aliases.val.contains ps[j.val].value then none else
          let (loser,winner) := if i < j then (j,i) else (i,j)
          let src : Parameter := ps[loser.val]
          let dst : Parameter := ps[winner.val]
          if same : src.agrees dst norm then
            some ⟨(src.value,dst.value),
              .merge (Array.getElem_mem loser.isLt) (Array.getElem_mem winner.isLt) norm prior same⟩
          else none
        if edit?.all (fun e => e.val.2 == p.value) then
          if priorLeaders.isSome && !js.contains i then leaders := leaders.insert key (i :: js)
          -- Only a surviving, nonuniform column may need another visit,
          -- and only its current parameter inputs can be substituted.
          if first then
            for v in p.inputs do
              let current := norm v
              if current matches .param .. then
                users := users.alter current fun us => some (i :: us.getD [])
        let some edit := edit? | continue
        pure edit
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
