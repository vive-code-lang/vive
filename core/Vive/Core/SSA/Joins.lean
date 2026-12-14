-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Names
import Std.Data.HashSet.Basic
import Std.Data.HashMap.AdditionalOperations

/-! The SSA builder shares a predecessor list among a block's
    parameters. Its cached edge order and arity describe exactly the
    input rows stored when it creates each parameter. -/
namespace Vive.Core.SSA.Parameter

/-- Accumulate distinct inputs in reverse order of first occurrence. -/
structure IncomingValues where
  values : List Value := []
  overrides : Std.HashMap Edge Value := {}
  seen : Std.HashSet Value := {}

@[inline] def IncomingValues.add (common : Value) : IncomingValues → Edge × Value → IncomingValues
  | ⟨values,overrides,seen⟩, (e,v) =>
    let overrides := if v == common then overrides else overrides.insert e v
    let (present,seen) := seen.containsThenInsert v
    ⟨if present then values else v :: values, overrides, seen⟩

@[inline] def packed (value : Value) (edges : List Edge) (arity : Nat) (common : Value) (rows : List (Edge × Value)) : Parameter :=
  let t := rows.foldl (IncomingValues.add common) {}
  ⟨value,edges,arity,common,t.overrides,t.values.reverse⟩

@[inline] private def majorityCandidate (incoming : List (Edge × Value)) : Value := Id.run do
  let mut common := Value.vacant
  let mut votes := 0
  for (_,v) in incoming do
    if votes == 0 then common := v
    votes := if v == common then votes+1 else votes-1
  return common

def pack (value : Value) (edges : List Edge) (arity : Nat) (incoming : List (Edge × Value)) : Parameter :=
  -- Two-way joins store both inputs, including when their values coincide.
  if arity ≤ 2 then ⟨value,edges,arity,.vacant,{},incoming.map Prod.snd⟩
  else packed value edges arity (majorityCandidate incoming) incoming

def rename (p : Parameter) (norm : Value → Value) : Parameter :=
  let common := norm p.common
  let overrides := if p.overrides.isEmpty then p.overrides else
    p.overrides.filterMap fun _ raw =>
      let v := norm raw
      if v == common then none else some v
  {p with common, inputs := p.inputs.map norm, overrides}

inductive Built : Parameter → Prop where
  | fresh (key : Value) (rows : List (Edge × Value)) : Built (pack key (rows.map Prod.fst) rows.length rows)
  | renamed : Built p → Built (p.rename norm)

/-- Only the ordered parameter array is stored in the mutable reference. -/
abbrev Batch := {ps : Array Parameter // ∀ p ∈ ps, Built p}

@[inline] def Batch.rename (ps : Batch) (removed : Value → Bool) (norm : Value → Value) : Batch :=
  ⟨ps.1.filterMap (fun p => if removed p.value then none else some (p.rename norm)),by
    intro p member
    obtain ⟨q,found,eq⟩ := Array.mem_filterMap.mp member
    split at eq
    · contradiction
    · cases Option.some.inj eq; exact .renamed (ps.2 _ found)⟩

end Vive.Core.SSA.Parameter
