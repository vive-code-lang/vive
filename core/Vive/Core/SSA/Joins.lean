-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Names
import Std.Data.HashSet.Basic
import Std.Data.HashMap.AdditionalOperations

/-! The SSA builder shares a predecessor list among a block's
    parameters. Its cached edge order and arity describe exactly the
    input rows stored when it creates each parameter. -/
namespace Vive.Core.SSA.Parameter

def pack (value : Value) (edges : List Edge) (arity : Nat) (incoming : List (Edge × Value)) : Parameter := Id.run do
  -- Two-way joins carry their two words directly. They need no dictionary
  -- or incidence index, including when both edges carry the same definition.
  if arity ≤ 2 then return ⟨value,edges,arity,.vacant,{},incoming.map Prod.snd⟩
  let mut common := Value.vacant
  let mut votes := 0
  for (_,v) in incoming do
    if votes == 0 then common := v
    votes := if v == common then votes+1 else votes-1
  let mut overrides := {}
  let mut seen : Std.HashSet Value := {}
  let mut inputs := []
  for (edge,v) in incoming do
    if v != common then overrides := overrides.insert edge v
    unless seen.contains v do
      seen := seen.insert v
      inputs := v :: inputs
  return ⟨value,edges,arity,common,overrides,inputs.reverse⟩

def rename (p : Parameter) (norm : Value → Value) : Parameter :=
  let common := norm p.common
  let overrides := if p.overrides.isEmpty then p.overrides else
    p.overrides.filterMap fun _ raw =>
      let v := norm raw
      if v == common then none else some v
  {p with common, inputs := p.inputs.map norm, overrides}

def Describes (valid : Edge → Value → Prop) (rows : List (Edge × Value)) :=
  ∀ e v, (e,v) ∈ rows → valid e v

abbrev Rows (valid : Edge → Value → Prop) (order : List Edge) :=
  {rows : List (Edge × Value) // rows.map Prod.fst = order ∧ Describes valid rows}

@[specialize] def gather [Monad m] {keys : List Edge → Prop} {valid : Edge → Value → Prop}
    (read : (e : Edge) → m {v // valid e v}) (todo : List Edge) (seen : List (Edge × Value))
    (order : keys (todo.reverse ++ seen.map Prod.fst)) (holds : Describes valid seen) :
    m {rs : List (Edge × Value) // keys (rs.map Prod.fst) ∧ Describes valid rs} :=
  match todo with
  | [] => pure ⟨seen,order,holds⟩
  | e :: rest => do
    let v ← read e
    have yes : Describes valid ((e,v.val) :: seen) := by
      intro k w hit
      rcases List.mem_cons.mp hit with eq | before
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact v.property
      exact holds k w before
    gather read rest ((e,v.val) :: seen) (by simpa [List.reverse_cons,List.append_assoc] using order) yes

@[inline] def rows [Monad m] {valid : Edge → Value → Prop} (read : (e : Edge) → m {v // valid e v}) (edges : List Edge) :
    m (Rows valid edges.reverse) :=
  gather (keys := (· = edges.reverse)) read edges [] (by simp) (by simp [Describes])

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
