-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Template.Reader
import ViveProofs.Grammar.Layout

/-! In a template the first word of a statement can be a syntax input.
    Match all of its tokens at their original columns. -/
namespace ViveProofs.Grammar.Layout.Template
open Vive.Surface (Token)
open Vive.Surface.Frame.Template (entry progress)
open Parser.Layout.Template (Entry)

/-- Only an unbraced formal supplies a bare word. Every hole in a
    joined word must name a visible syntax input. -/
def Bound (names : Array String) (xs : Array Token) (i j : Nat) :=
  if j = i+1 then xs[i]!.text ∈ names else
    ∀ k ∈ List.range' i (j-i), xs[k]!.text = "{" →
      xs[k+1]!.text ∈ names ∨ ("{" ++ xs[k+1]!.text ++ "}") ∈ names

instance : Decidable (Bound ns xs i j) := by unfold Bound; infer_instance

private def keywords (ns : Array String) (xs : Array Token) (i : Nat) : List Token :=
  if _live : i < xs.size then
    let p := entry xs i
    let more := keywords ns xs p.1
    if Bound ns xs i p.1 then p.2 :: more else more
  else []
termination_by xs.size-i
decreasing_by have := progress _live; omega

private theorem selected (member : w ∈ keywords ns xs i) :
    ∃ j k, Entry xs j k w ∧ Bound ns xs j k := by
  rw [keywords] at member
  split at member
  · rename_i live
    obtain ⟨j,t,e⟩ := Entry.exists_ xs live
    simp only [e.read] at member
    split at member
    · rename_i ok
      rcases List.mem_cons.mp member with rfl | rest
      · exact ⟨_,_,e,ok⟩
      · exact selected rest
    · exact selected member
  · contradiction
termination_by xs.size-i
decreasing_by all_goals have := e.bounds; omega

def covers (last : Bool) (t w : Token) :=
  t.line == w.line && w.column ≤ t.column &&
    (if last then t.endColumn == w.endColumn else t.endColumn < w.endColumn)

def scope (ns : Array String) (xs : List Token) : Vocabulary Token :=
  if ns.isEmpty then vocabulary else
    let words := keywords ns xs.toArray 0
    { vocabulary with
      token := fun kind t => match kind with
        | "KEYWORD-PART" => !marker t && words.any (covers false t)
        | "KEYWORD-END" => !marker t && words.any (covers true t)
        | _ => vocabulary.token kind t }

/-- Locate a keyword token in the same maximal word read by the
    template lexer and recover its binding requirements. -/
theorem keyword_origin (last : Bool)
    (h : (scope names xs).token (if last then "KEYWORD-END" else "KEYWORD-PART") t) :
    ∃ i j w, Entry xs.toArray i j w ∧ Bound names xs.toArray i j ∧ covers last t w := by
  unfold scope at h
  split at h
  · cases last <;> simp [vocabulary, Lexical.vocabulary] at h
  · have found : (keywords names xs.toArray 0).any (covers last t) := by
      cases last <;> exact (Bool.and_eq_true_iff.mp h).2
    obtain ⟨w,mem,place⟩ := List.any_eq_true.mp found
    obtain ⟨i,j,e,b⟩ := selected mem
    exact ⟨i,j,w,e,b,place⟩

end ViveProofs.Grammar.Layout.Template
