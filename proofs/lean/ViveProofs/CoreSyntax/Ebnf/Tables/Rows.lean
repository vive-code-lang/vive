-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Tables.Tokens
import ViveProofs.CoreSyntax.Ebnf.FrameSequence

/-! A nonempty row of lexical entries followed by the line marker.
    A body contains its rows in written order. -/
namespace ViveProofs.CoreSyntax.Ebnf.Tables
open Grammar.Rule (ref many)

def Row (words : List String) := words ≠ [] ∧ ∀ s ∈ words, Value s

instance : Decidable (Row ws) := inferInstanceAs (Decidable (ws ≠ [] ∧ ∀ s ∈ ws, Value s))

def printed (words : List String) := words ++ ["\n"]

theorem Rules.all (r : Rules g) : Accepts g (many word_) ws ↔ ∀ s ∈ ws, Value s := by
  rw [series r.entry_iff]
  simp

theorem Rules.row_iff (r : Rules g) (ws) : Accepts g (ref "table-row") ws ↔ ∃ line, Row line ∧ ws = printed line := by
  rw [reference (r.forms "table-row" row (by simp [shapes]))]
  simp only [row,sequence,r.entry_iff,r.all,newline_iff]
  constructor
  · rintro ⟨_,_,rfl,⟨s,lit,rfl⟩,xs,_,rfl,more,rfl⟩
    exact ⟨s::xs,⟨by simp,List.forall_mem_cons.mpr ⟨lit,more⟩⟩,rfl⟩
  · rintro ⟨(_|⟨s,xs⟩),⟨ne,words⟩,rfl⟩
    · contradiction
    · obtain ⟨lit,ok⟩ := List.forall_mem_cons.mp words
      exact ⟨[s],_,rfl,⟨s,lit,rfl⟩,xs,_,rfl,ok,rfl⟩

def content (rows : List (List String)) := "\n" :: (rows.flatMap printed ++ ["end","\n"])

theorem Rules.body_iff (r : Rules g) : Accepts g body ws ↔ ∃ rows, (∀ line ∈ rows, Row line) ∧ ws = content rows := by
  have lines {xs} := series (ws := xs) r.row_iff
  simp only [body,sequence,newline_iff,literal_iff,lines]
  constructor
  · rintro ⟨_,_,rfl,rfl,_,_,rfl,⟨rs,ok,rfl⟩,_,_,rfl,rfl,rfl⟩
    exact ⟨rs,ok,rfl⟩
  · rintro ⟨rs,ok,rfl⟩
    exact ⟨["\n"],_,rfl,rfl,rs.flatMap printed,_,rfl,⟨rs,ok,rfl⟩,["end"],_,rfl,rfl,rfl⟩

end ViveProofs.CoreSyntax.Ebnf.Tables
