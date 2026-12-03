-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Written
import ViveProofs.CoreSyntax.Ebnf.Parts

/-! Derivations composed from clauses and lines whose physical
    words retain their separate groups of packed terminals. -/
namespace ViveProofs.CoreSyntax.Ebnf.Written

theorem packed (word : Packed g t w) : Written g t [w] := by
  obtain ⟨ws,h,text⟩ := word
  exact ⟨[ws],.cons (.inl text.symm) .nil,by simpa using h⟩

theorem ofParts {ts : List (List String)} (h : Accepts g t ts.flatten) : Written g t (ts.map pack) := by
  refine ⟨ts,?_,h⟩
  clear h
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (.inl rfl) ih

theorem ofTokens (h : Accepts g term ws) : Written g term ws := by
  let parts := ws.map (fun w => [w])
  have flat (xs : List String) : (xs.map (fun w => [w])).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons w xs ih => simp [ih]
  have normalized : Accepts g term parts.flatten := by simpa [parts,flat] using h
  simpa [parts,List.map_map,Function.comp_def] using ofParts normalized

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
