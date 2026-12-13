-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import ViveProofs.CoreSyntax.Header.Procedure
import ViveProofs.CoreSyntax.Spans

/-! Read one ordinary header from its lexical source intervals. -/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source

theorem source_header (ws : List String)
    (ok : (visibleHeader ws).take 2 ≠ ["private","private"]) :
    sourceHeader (visibleHeader ws) = ws := by
  cases ws with
  | nil => simp [sourceHeader,visibleHeader,usesPublicMarker]
  | cons t ts =>
    by_cases pub : t = "pub"
    · subst t
      by_cases h : usesPublicMarker ts
      · have no : ts.head? ≠ some "private" := by
          intro priv
          cases ts <;> simp_all [usesPublicMarker]
        simp [visibleHeader,visibilityWords,sourceHeader,h,no]
      · have : ¬usesPublicMarker ("pub"::ts) := by simp [usesPublicMarker]
        simp [visibleHeader,sourceHeader,h,this]
    by_cases hidden : t = "private"
    · subst t
      by_cases h : usesPublicMarker ts
      · simp [visibleHeader,visibilityWords,h] at ok
      · have : ¬usesPublicMarker ("private"::ts) := by simp [usesPublicMarker]
        simp [visibleHeader,sourceHeader,h,this]
    by_cases h : usesPublicMarker (t::ts) <;>
      simp [sourceHeader,visibleHeader,visibilityWords,pub,hidden,h]

def Visible (source words : List String) : Prop :=
  source = words ∨ source = "private" :: words ∨ source = "policy" :: words

theorem declaration_visible (d : Declaration) : Visible d.header.words d.words := by
  unfold Visible Declaration.words
  split <;> simp_all

theorem stable_words {d : Declaration} (auth : d.header.words = visibleHeader raw)
    (kind : d.words.head? = some k)
    (stable : k ∉ ["proc","method","extern","asm","ambient","table","map","policy","private"]) :
    d.header.words = raw := by
  obtain ⟨tail,args⟩ := List.head?_eq_some_iff.mp kind
  have shape := declaration_visible d
  rw [args] at shape
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at stable
  have valid : (visibleHeader raw).take 2 ≠ ["private","private"] := by
    rw [←auth]
    rcases shape with e | e | e <;> simp [e,stable]
  rw [←source_header raw valid,←auth]
  rcases shape with e | e | e <;> simp [sourceHeader,e,usesPublicMarker,stable]

private theorem Head.strip (h : Head words name sig) (marks : Visible d.header.words words) :
    Declaration.words d = words := by
  rcases h with rfl | rfl | rfl <;> rcases marks with h | h | h <;>
    simp [Declaration.words, h]

/-- The declaration prefix in a source line and the following header. -/
def Physical (source : List String) (p : Procedure) : Prop :=
  ∃ words, Visible source words ∧ Ordinary words p

theorem physical_iff (normal : d.words.head? ≠ some "extern") :
    Declaration.parseProcedure d = .ok p ↔ Physical d.header.words p := by
  rw [ordinary_iff normal]
  constructor
  · exact fun h => ⟨_, declaration_visible _, h⟩
  · rintro ⟨words, marks, h⟩
    have eq : d.words = words := by
      obtain ⟨_,_,head,_⟩ := h
      exact head.strip marks
    rwa [eq]

/-- If the declaration contains the tokens of this physical line, its
    ordinary signature has exactly the grammar of those source spans.
    File indices, alias expansion and type resolution are subsequent steps. -/
theorem parse_line_iff (normal : d.words.head? ≠ some "extern") (at_ : LineBoundary s start stop)
    (input : d.header.words = visibleHeader (lineTokens ⟨s,⟨start⟩,⟨stop⟩⟩)) :
    Declaration.parseProcedure d = .ok p ↔
      ∃ ts, Tokens s stop start ts ∧ Physical (visibleHeader (ts.map (Token.text s))) p := by
  obtain ⟨ts,lexed,spelled⟩ := (lineTokens_iff ⟨s,⟨start⟩,⟨stop⟩⟩ at_.ordered at_.valid).mp rfl
  rw [physical_iff normal, input, ← spelled]
  constructor
  · exact fun h => ⟨ts,lexed,h⟩
  · rintro ⟨us,other,h⟩
    rwa [lexed.unique at_.valid other]

end ViveProofs.CoreSyntax.Header
