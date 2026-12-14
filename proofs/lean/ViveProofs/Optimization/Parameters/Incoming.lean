-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Parameters.Rows

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA
open Parameter (packed)

abbrev join (key : SSA.Value) (rows : List Row) := Parameter.pack key (rows.map Prod.fst) rows.length rows

theorem shape (key : SSA.Value) (es : List Edge) (n : Nat) (xs : List Row) :
    let p := Parameter.pack key es n xs
    p.value = key ∧ p.arity = n ∧ p.edges = es := by
  by_cases h : n ≤ 2
  · simp [small h]
  · obtain ⟨c,eq⟩ := compressed (v := key) (es := es) (xs := xs) h
    simp [eq,packed]

private theorem first {xs : List Row} (hit : e ∈ xs.map Prod.fst) :
    ∃ v, (e,v) ∈ xs ∧ (xs.map Prod.snd)[(xs.map Prod.fst).idxOf e]? = some v := by
  induction xs with
  | nil => contradiction
  | cons item xs ih =>
    obtain ⟨k,v⟩ := item
    by_cases same : k = e
    · subst k; exact ⟨v,.head _,by simp⟩
    · obtain ⟨val,m,at_⟩ := ih (by simpa [Ne.symm same] using hit)
      exact ⟨val,.tail _ m,by simpa [List.idxOf_cons,cond_eq_if,same,Ne.symm same] using at_⟩

private theorem paired (xs : List Row) : (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- A lookup on any recorded edge chooses one of that edge's
source values. Overrides and the shared default both satisfy this. -/
theorem lookup (row : (e,v) ∈ xs) : (e,(join key xs).onEdge e) ∈ xs := by
  unfold join
  by_cases two : xs.length ≤ 2
  · obtain ⟨w,mem,hit⟩ := first (List.mem_map_of_mem (f := Prod.fst) row)
    simpa only [small two,Parameter.onEdge,two,↓reduceIte,hit,Option.getD_some] using mem
  · obtain ⟨c,eq⟩ := compressed (v := key) (es := xs.map Prod.fst) (xs := xs) two
    simpa only [eq,packed,Parameter.onEdge,two,↓reduceIte] using (store xs c).lookup row

def Complete (p : Parameter) := ∀ e v, (e,v) ∈ p.incoming → v ∈ p.inputs

theorem covered (rows : List Row) : Complete (join key rows) := by
  have eq := shape key (rows.map Prod.fst) rows.length rows
  intro e v mem
  unfold Parameter.incoming at mem
  split at mem
  · exact (List.of_mem_zip mem).2
  · obtain ⟨src,source,row⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj row
    change src ∈ (Parameter.pack key (rows.map Prod.fst) rows.length rows).edges at source
    rw [eq.2.2] at source
    obtain ⟨⟨edge,val⟩,m,rfl⟩ := List.mem_map.mp source
    exact (inputs rows).mpr (List.mem_map_of_mem (f := Prod.snd) (lookup (key := key) m))

def Functional (xs : List Row) := ∀ e v w, (e,v) ∈ xs → (e,w) ∈ xs → v = w

theorem Functional.get (h : Functional xs) (row : (e,v) ∈ xs) : (join key xs).onEdge e = v :=
  h _ _ _ (lookup row) row

/-- Assigning one value per edge makes the compressed parameter
decode to the original sequence, in exactly its original order. -/
theorem Functional.roundtrip (h : Functional xs) : (join key xs).incoming = xs := by
  by_cases two : xs.length ≤ 2
  · simp only [join,small two,Parameter.incoming,two,↓reduceIte,paired]
  · have ⟨_,n,ks⟩ := shape key (xs.map Prod.fst) xs.length xs
    rw [Parameter.incoming,show (join key xs).arity = _ from n,if_neg two,show (join key xs).edges = _ from ks,List.map_map]
    have same : xs.map ((fun e => (e,(join key xs).onEdge e)) ∘ Prod.fst) = xs.map id :=
      List.map_congr_left (fun (e,v) m => by simp [h.get m])
    simpa using same

end ViveProofs.Optimization.Parameters
