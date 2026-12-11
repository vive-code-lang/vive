-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Parameters.Incoming
import ViveProofs.Optimization.Parameters.Overrides

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

private theorem defaulted (p : Parameter) (e : Edge) (f : SSA.Value → SSA.Value) :
    (p.rename f).overrides.getD e (f p.common) = f (p.overrides.getD e p.common) := by
  simp only [Parameter.rename,Std.HashMap.getD_eq_getD_getElem?]
  by_cases empty : p.overrides.isEmpty
  · simp [empty,Std.HashMap.getElem?_of_isEmpty empty]
  simp only [if_neg empty,Overrides.filterMap]
  cases p.overrides[e]? with
  | none => rfl
  | some v =>
    by_cases same : f v = f p.common <;> simp [same]

private theorem named (es : List Edge) (vs : List SSA.Value) (f : SSA.Value → SSA.Value) :
    es.zip (vs.map f) = (es.zip vs).map (fun r => (r.1,f r.2)) := by
  induction es generalizing vs with
  | nil => simp
  | cons e es ih => cases vs <;> simp [ih]

/-- Alias substitution commutes with decoding a parameter. An
override that resolves to the shared default can be discarded. -/
theorem rename (p : Parameter) (f : SSA.Value → SSA.Value) :
    (p.rename f).incoming = p.incoming.map (fun r => (r.1,f r.2)) := by
  have width : (p.rename f).arity = p.arity := rfl
  have keys : (p.rename f).edges = p.edges := rfl
  simp only [Parameter.incoming,width,keys]
  split
  · exact named p.edges p.inputs f
  · rename_i many
    rw [List.map_map]
    apply List.map_congr_left
    intro edge _
    simp only [Parameter.onEdge,width,many,↓reduceIte,Function.comp_apply]
    exact congrArg (edge,·) (defaulted p edge f)

theorem Complete.rename (ok : Complete p) (f : SSA.Value → SSA.Value) : Complete (p.rename f) := by
  intro e x mem
  rw [Parameters.rename] at mem
  obtain ⟨⟨k,v⟩,hit,eq⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨v,ok _ _ hit,(Prod.mk.inj eq).2⟩

end ViveProofs.Optimization.Parameters
