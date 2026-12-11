-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve.Names
import ViveProofs.Grammar.Identifier
import ViveProofs.Inference.Persistence.Across
import ViveProofs.Wire.Component

namespace ViveProofs.Inference.Persistence
open Vive.Surface.Resolve

abbrev Plain (s : String) := '$' ∉ s.toList

private theorem reserved (hyphen : Bool) : ¬Grammar.Lexical.Subsequent '$' hyphen := by
  unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  cases hyphen <;> decide

theorem plain_of_lexical (h : Grammar.Lexical.Name s hyphen) : Plain s := by
  unfold Grammar.Lexical.Name at h
  unfold Plain
  cases eq : s.toList <;> rw [eq] at h
  · contradiction
  · simp only [List.mem_cons,not_or]
    constructor
    · intro eq; cases eq
      exact reserved hyphen (.inl h.1)
    · exact fun mem => reserved hyphen (h.2 '$' mem)

private theorem append (a : Plain x) (b : Plain y) : Plain (x ++ y) := by
  simp [Plain] at *
  exact ⟨a,b⟩

/-- Encoded components use only the native identifier alphabet. -/
theorem plain_component (s) : Plain (Vive.Identifier.component s) := by
  intro mem
  rcases Wire.Component.alphabet mem with valid|marker <;> contradiction

private theorem call_original (tail : String) (h : Plain tail) : Original ("$call_" ++ tail) := by
  intro base i eq
  rw [String.append_assoc] at eq
  have key := congrArg String.toList eq
  change base.toList ++ ('$'::'i'::'n'::'s'::'t'::'a'::'n'::'c'::'e'::(toString i).toList) =
    '$'::'c'::'a'::'l'::'l'::'_'::tail.toList at key
  cases b : base.toList <;> rw [b] at key
  · cases key
  · have bad : '$' ∈ ('c'::'a'::'l'::'l'::'_'::tail.toList) := by
      rw [←(List.cons.inj key).2]
      simp
    simp [Plain] at *
    contradiction

/-- Both ordinary qualified names and the component encoding used
    for dotted members avoid the numeric instance suffix. -/
theorem original_of_canonical (names : Names) (m : Plain moduleName) (n : Plain name) (kind) :
    Original (names.canonical moduleName name kind) := by
  unfold Names.canonical
  split
  · simp only [String.append_assoc]
    apply call_original
    exact append (plain_component _) (append (by decide) (plain_component _))
  · by_cases h : (if kind then names.qualifiedTypes else moduleName != names.root)
    · rw [if_pos h]
      exact original_of_name (append (append m (by decide : Plain ".")) n)
    · rw [if_neg h]
      exact original_of_name n

end ViveProofs.Inference.Persistence
