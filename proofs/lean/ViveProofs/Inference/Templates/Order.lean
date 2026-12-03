-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Targets

/-! Generated workers follow first occurrence order. Repeating
    a nominal key adds a requesting site at its prior position. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

private def addKey (prior : List Key) (c : Occurrence) := if c.key ∈ prior then prior else prior ++ [c.key]

def ordered (log : List Occurrence) := log.foldl addKey []

private theorem add_mem (ks) (c : Occurrence) (k) : k ∈ addKey ks c ↔ k ∈ ks ∨ c.key = k := by
  by_cases eq : c.key = k
  · subst k
    unfold addKey
    split <;> simp_all
  · unfold addKey
    split <;> simp [eq, Ne.symm eq]

theorem ordered_mem (log : List Occurrence) (k : Key) : k ∈ ordered log ↔ Appears log k := by
  have all (init : List Key) (xs : List Occurrence) : k ∈ xs.foldl addKey init ↔ k ∈ init ∨ Appears xs k := by
    induction xs generalizing init with
    | nil => simp [Appears]
    | cons x xs ih =>
      rw [List.foldl_cons, ih, add_mem]
      simp [Appears, or_assoc]
  simpa [ordered] using all [] log

theorem order_next (h : Links xs s) (r : TemplateCall) (a : Ty) :
    ordered (xs ++ [issued s r a]) =
      if key r a ∈ s.names then ordered xs else ordered xs ++ [key r a] := by
  have step : ordered (xs ++ [issued s r a]) = addKey (ordered xs) (issued s r a) := by simp [ordered]
  rw [step]
  change (if key r a ∈ ordered xs then _ else _) = _
  simp only [ordered_mem, ← h.used]
  rfl

structure InOrder (log : List Occurrence) (ns : Names) : Prop where
  count : (ordered log).length = ns.size
  position : ∀ (k : Key) n, ns[k]? = some n → (ordered log)[suffix n]? = some k

theorem InOrder.empty : InOrder [] {} := ⟨rfl, by simp⟩

theorem Issued.order (step : Issued ts r a s q next z) (links : Links xs s) (h : InOrder xs s.names) :
    InOrder (xs ++ [issued s r a]) next.names := by
  have count := h.count
  cases step with
  | reused cached _ =>
    have has : s.names[key r a]?.isSome := by simp [cached]
    have mem : key r a ∈ s.names := by simpa using has
    constructor <;> rw [order_next links, if_pos mem]
    · exact count
    · exact h.position
  | made miss _ _ _ _ _ _ _ _ =>
    have absent : key r a ∉ s.names := by simpa using miss
    constructor <;> rw [order_next links, if_neg absent]
    · simp [Instances.record,created,fresh_size miss,count]
    intro k n found
    simp only [Instances.record,created,Std.HashMap.getElem?_insert,beq_iff_eq] at found
    split at found
    · subst k
      cases found
      simp [freshName,suffix_generated,←count]
    · have old := h.position k n found
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1, old]

end ViveProofs.Inference.Templates
