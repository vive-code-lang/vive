-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Binding

/-! Printing a binding places its grants after the physical operands. -/
namespace ViveProofs.CoreSyntax.Call
open Vive.Source (Call)

private theorem assembled (inputs : Operands xs ops)
    (args : ∀ n ∈ xs, grant n = false) (marks : ∀ g ∈ gs, grant g = true) : Binding (xs ++ gs) ⟨ops,gs⟩ := by
  have a : places xs = xs := List.filter_eq_self.mpr (by simpa using args)
  have b : places gs = [] := List.filter_eq_nil_iff.mpr (by simpa using marks)
  have c : grants xs = [] := List.filter_eq_nil_iff.mpr (by simpa using args)
  have d : grants gs = gs := List.filter_eq_self.mpr marks
  constructor
  · rw [places,List.filter_append,← places,← places,a,b,List.append_nil]
    exact inputs
  · rw [grants,List.filter_append,← grants,← grants,c,d]
    rfl

theorem Printable.binding (h : Printable c) : Binding c.words c := by
  obtain ⟨ops,gs⟩ := c
  obtain ⟨marks,args,noDash⟩ := h
  cases ops with
  | none => exact assembled (xs := []) .infer args marks
  | some xs =>
    cases xs with
    | nil =>
      have ordinary : ∀ n ∈ ["-"], grant n = false := by simp; decide
      exact assembled .dash ordinary marks
    | cons first rest =>
      exact assembled (xs := first :: rest) (.listed (by simp) (fun e => noDash (congrArg some e))) args marks

theorem read_words_iff (c : Call) : Call.parse c.words = c ↔ Printable c :=
  ⟨fun h => (parse_iff.mp h).printable,fun h => parse_iff.mpr h.binding⟩

theorem reparse (ws : List String) : Call.parse (Call.parse ws).words = Call.parse ws :=
  (read_words_iff _).mpr (parse_iff.mp rfl).printable

theorem Binding.words (h : Binding ws c) (mem : w ∈ c.words) : w ∈ ws := by
  obtain ⟨ops,gs⟩ := c
  obtain ⟨sel,marks⟩ := h
  rcases List.mem_append.mp mem with arg | grant
  · have m : w ∈ places ws := by
      generalize places ws = ps at sel ⊢
      cases sel <;> simp_all [Call.operandWords]
    exact (List.mem_filter.mp m).1
  · rw [marks] at grant
    exact (List.mem_filter.mp grant).1

end ViveProofs.CoreSyntax.Call
