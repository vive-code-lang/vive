-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Model

/-! A local identifier designates a source signature position.
    Copying this association on an alias preserves the receiver's
    identity even when a later binding shadows its original name. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

abbrev Lexicon := String → Option Address

def bind (names : Lexicon) (k : String) (a : Address) : Lexicon := fun x => if k = x then some a else names x

def locals (key : String) (p : Plan) : Lexicon :=
  p.inputs.zipIdx.foldl (fun m x => bind m x.1.1.text (key,x.2)) (fun _ => none)

def output (key : String) (p : Plan) : Address := (key,p.inputs.length)

def lookup (ns : Lexicon) (ρ : Family) : Discovery.Names := fun k => (ns k).map ρ

inductive Location (q : Problem) : Option Var → Option Address → Prop where
  | none : Location q none none
  | here (slot : reference q a = some i) : Location q (some i) (some a)

theorem Location.found (h : Location q i (some a)) : ∃ v, i = some v ∧ reference q a = some v := by
  cases h with | here r => exact ⟨_,rfl,r⟩

theorem Location.absent (h : Location q i Option.none) : i = Option.none := by cases h; rfl

theorem Location.matches (h : Location q i a) (same : Realizes q σ ρ) :
    Discovery.Matches i σ = Matches a ρ := by
  funext t
  cases h with
  | none => simp [Matches,Discovery.Matches]
  | here slot => simp [Matches,Discovery.Matches,same _ _ slot]

theorem Location.map (h : Location q i a) (same : Realizes q σ ρ) : i.map σ = a.map ρ := by
  cases h with
  | none => rfl
  | here slot => simp [same _ _ slot]

def Scope (q : Problem) (vs : Discovery.Conditional.Variables) (ns : Lexicon) :=
  ∀ (k : String), Location q vs[k]? (ns k)

theorem Scope.lookup (h : Scope q vs ns) (m : Realizes q σ ρ) :
    Discovery.Conditional.names vs σ = Guarded.lookup ns ρ :=
  funext fun k => (h k).map m

theorem Scope.insert (h : Scope q vs ns) (slot : reference q a = some i) (key : String) :
    Scope q (vs.insert key i) (bind ns key a) := by
  intro k
  rw [Std.HashMap.getElem?_insert]
  by_cases eq : key = k
  · simpa [bind,eq] using Location.here slot
  · simpa [bind,eq] using h k

theorem Scope.within (h : Scope q vs ns) (ρ : Family) : NamesWithin (Guarded.lookup ns ρ) vs.keys := by
  intro k t found
  obtain ⟨a,here,_⟩ := Option.map_eq_some.mp found
  have slot := h k
  rw [here] at slot
  cases hit : vs[k]? with
  | none => rw [hit] at slot; cases slot
  | some _ => simp [Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]

theorem output_slot (sig : q.signatures[k]? = some f) :
    reference q (output k (layout q.store f)) = some f.result := by
  simpa [output,layout] using reference_result sig

private theorem extend (params : List (Formal × Nat)) (h : Scope q vs ns)
    (hits : ∀ x ∈ params, reference q (k,x.2) = some x.1.2.1) :
    Scope q (params.foldl (fun m x => m.insert x.1.1.text x.1.2.1) vs)
      (params.foldl (fun m x => bind m x.1.1.text (k,x.2)) ns) := by
  induction params generalizing vs ns with
  | nil => exact h
  | cons x ps ih => exact ih (h.insert (hits _ (.head _)) _) (fun _ mem => hits _ (.tail _ mem))

theorem initial_scope (hit : q.signatures[k]? = some f) :
    Scope q (Discovery.Conditional.bindings f) (locals k (layout q.store f)) := by
  have hits : ∀ x ∈ f.params.toList.zipIdx, reference q (k,x.2) = some x.1.2.1 := by
    rintro ⟨a,i⟩ mem
    obtain ⟨b,eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp mem)
    change f.params[i] = a at eq
    rw [←eq]
    exact reference_param hit i b
  have blank : Scope q {} (fun _ => none) := by intro k; simpa using (Location.none (q := q))
  unfold Discovery.Conditional.bindings locals layout
  dsimp only
  rw [←List.map_zipIdx,List.foldl_map]
  conv => arg 2; rw [←List.zipIdx_map_fst 0 f.params.toList, List.foldl_map]
  exact extend _ blank hits

end ViveProofs.Inference.Headers.Guarded
