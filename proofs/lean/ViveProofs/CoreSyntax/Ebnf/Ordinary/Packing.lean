-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Written
import ViveProofs.CoreSyntax.Ebnf.Parts
import ViveProofs.CoreSyntax.Ebnf.FrameSequence

/-! Derivations composed from clauses and lines whose physical
    words retain their separate groups of packed terminals. -/
namespace ViveProofs.CoreSyntax.Ebnf.Written

theorem packed (word : Packed g t w) : Written g t [w] :=
  whole word

theorem ofParts {ts : List (List String)} (h : Accepts g t ts.flatten) : Written g t (ts.map pack) := by
  refine ⟨ts,?_,h⟩
  clear h
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (.inl rfl) ih

theorem ofTokens (h : Accepts g term ws) : Written g term ws :=
  ofWords h

theorem ref (link : g.lookup key = some term) (h : Written g term ws) : Written g (.ref key) ws := by
  obtain ⟨ts,b,d⟩ := h
  exact ⟨ts,b,.ref link d⟩

theorem flag (key : String) (enabled : Bool) : Written g (.optional (.literal key)) (if enabled then [key] else []) := by
  cases enabled
  · exact absent
  · exact (lit _).present

theorem repeated (items : ∀ ws ∈ (groups : List (List String)), Written g t ws) : Written g (.many t) groups.flatten := by
  induction groups with
  | nil => exact nil
  | cons ws groups ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp items
    exact first.more (ih rest)

theorem series (full : ws ≠ []) (h : ∀ w ∈ ws, Written g t [w]) : Written g (.seq t (.many t)) ws := by
  cases ws with
  | nil => contradiction
  | cons w ws =>
    obtain ⟨hw,more_⟩ := List.forall_mem_cons.mp h
    exact hw.seq (many more_)

end ViveProofs.CoreSyntax.Ebnf.Written
