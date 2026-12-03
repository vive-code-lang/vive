-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Binding

/-! Reprinting a binding puts its grants after its places. A leading
    place named with requires an explicit marker, so the call still
    has that place when it is read again. -/
namespace ViveProofs.CoreSyntax.Call
open Vive.Source (Call)

private theorem assembled (syntax_ : Introduction ws mode (xs ++ gs)) (inputs : Operands mode xs ops)
    (args : ∀ n ∈ xs, grant n = false) (marks : ∀ g ∈ gs, grant g = true) : Binding ws ⟨ops,gs⟩ := by
  have a : places xs = xs := List.filter_eq_self.mpr (by simpa using args)
  have b : places gs = [] := List.filter_eq_nil_iff.mpr (by simpa using marks)
  have c : grants xs = [] := List.filter_eq_nil_iff.mpr (by simpa using args)
  have d : grants gs = gs := List.filter_eq_self.mpr marks
  refine ⟨_,_,syntax_,?_,?_⟩
  · rw [places,List.filter_append,← places,← places,a,b,List.append_nil]
    exact inputs
  · rw [grants,List.filter_append,← grants,← grants,c,d]
    rfl

theorem Printable.binding (h : Printable c) : Binding c.words c := by
  obtain ⟨ops,gs⟩ := c
  obtain ⟨marks,args,noDash⟩ := h
  cases ops with
  | none =>
    have intro_ : Introduction gs false gs := by
      apply Introduction.compact
      cases gs with
      | nil => simp
      | cons g tail =>
        intro hit
        have e : g = "with" := Option.some.inj hit
        have m := marks g (.head _)
        rw [e] at m
        contradiction
    exact assembled (xs := []) intro_ .infer args marks
  | some xs =>
    cases xs with
    | nil =>
      have ordinary : ∀ n ∈ ["-"], grant n = false := by simp; decide
      exact assembled (xs := ["-"]) .explicit .dash ordinary marks
    | cons first rest =>
      have no : first :: rest ≠ ["-"] := fun e => noDash (congrArg some e)
      have list (mode : Bool) : Operands mode (first :: rest) (some (first :: rest)) := .listed (by simp) no
      by_cases keyword : first = "with"
      · subst first
        exact assembled .explicit (list true) args marks
      · rw [Call.words,Vive.Source.Call.operandWords.eq_4 (first :: rest) (by simp) (by simp [keyword])]
        exact assembled (.compact (by simp [keyword])) (list false) args marks

theorem read_words_iff (c : Call) : Call.parse c.words = c ↔ Printable c :=
  ⟨fun h => (parse_iff.mp h).printable,fun h => parse_iff.mpr h.binding⟩

theorem reparse (ws : List String) : Call.parse (Call.parse ws).words = Call.parse ws :=
  (read_words_iff _).mpr (parse_iff.mp rfl).printable

private theorem operand_word (mem : w ∈ Call.operandWords ops) :
    w ∈ ops.getD [] ∨ w = "with" ∨ w = "-" := by
  unfold Call.operandWords at mem
  split at mem <;> simp_all

theorem Binding.words (h : Binding ws c) (mem : w ∈ c.words) : w ∈ ws ∨ w = "with" ∨ w = "-" := by
  obtain ⟨_,args,intro_,sel,marks⟩ := h
  have original : args ⊆ ws := by cases intro_ <;> simp
  rcases List.mem_append.mp mem with arg | grant
  · rcases operand_word arg with place | marker
    · exact .inl (original (List.mem_filter.mp (sel.subset place)).1)
    · exact .inr marker
  · rw [marks] at grant
    exact .inl (original (List.mem_filter.mp grant).1)

end ViveProofs.CoreSyntax.Call
