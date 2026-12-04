-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Internal
import ViveProofs.CoreSyntax.Frame.Groups.Hidden
import ViveProofs.CoreSyntax.Frame.Groups.Individual

/-! Source spellability is witnessed by the Unicode grammar.
    A generated name whose initial components are separated by
    a space cannot be a single unquoted physical token. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Unicode (Sentence)

def Token (name : String) := ∃ chars ws, Sentence chars ws ∧ name ∈ ws

def Words (ws : List String) := ∀ w ∈ ws, Token w

theorem sentence (h : Sentence chars ws) : Words ws := fun _ mem => ⟨chars,ws,h,mem⟩

theorem tokens (text : String) : Words (Vive.Source.tokens text) := sentence ((Unicode.tokens_iff text).mp rfl)

def Bare (cs : List Char) := ∀ c ∈ cs, Unicode.advance {} c = {}

private theorem separated {head : List Char} (bare : Bare head) (e : n.toList = head ++ ' '::tail)
    (h : Sentence chars ws) : n ∉ ws := by
  have has : ' ' ∈ n.toList := by rw [e]; simp
  induction h with
  | eof | comment => simp
  | gap _ _ ih => exact ih
  | left _ ih | right _ ih =>
    refine fun mem => (List.mem_cons.mp mem).elim ?_ ih
    intro eq; rw [eq] at has; cases has <;> contradiction
  | @word src c cs rest tail h _ ih =>
    refine fun mem => (List.mem_cons.mp mem).elim ?_ ih
    intro eq
    rw [eq] at e
    change c::cs = _ at e
    rw [e] at h
    exact Body.stops _ bare h

def Spaced (head name : String) := ∃ suffix, name.toList = head.toList ++ ' ' :: suffix

theorem spaced (head : String) (bare : Bare head.toList) (e : Spaced head n) : ¬Token n := by
  rintro ⟨_,_,source,occurs⟩
  obtain ⟨_,word⟩ := e
  exact separated bare word source occurs

def Visible (n : String) := Token n → Header.Name n

theorem hidden (h : Schemas.Groups.Generated n) : Visible n := by
  rintro ⟨_,_,sentence,mem⟩
  rcases h with name | ⟨k,_,rfl⟩
  · exact name
  · exact (Schemas.Groups.lexical sentence k mem).elim

theorem generated (head : String) (bare : Bare head.toList) (e : Spaced head n) : Visible n :=
  fun token => (spaced head bare e token).elim

end ViveProofs.CoreSyntax.StorageOp.Authored
