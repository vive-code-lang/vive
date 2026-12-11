-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Words
import ViveProofs.CoreSyntax.Header.Foreign
import ViveProofs.CoreSyntax.Physical.Tables.Width

/-! The typed-storage EBNF enumerates the provider modes and table
    widths read by the Core declaration parser. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (literal ref)
open Vive.Core (tableWidth)
local infixr:60 " ⋅ " => Rule.seq

def modeRule :=
  Rule.alt (Rule.optional (literal "threadsafe") ⋅ literal "nounwind" ⋅ Rule.optional (literal "noescape" ⋅ Rule.optional (Rule.alt (literal "ambient") (Rule.alt (literal "default_fp") (literal "saved_fp")))))
    (literal "transfer" ⋅ literal "nounwind")

def widthRule := Rule.alt (literal "u8") (Rule.alt (literal "u16")
  (Rule.alt (literal "u32") (Rule.alt (literal "u64") (literal "word"))))

structure Storage (g : Rules) : Prop where
  mode : g.lookup "foreign-mode" = some modeRule
  width : g.lookup "table-width" = some widthRule

instance : Decidable (Storage g) :=
  decidable_of_iff (g.lookup "foreign-mode" = some modeRule ∧ g.lookup "table-width" = some widthRule)
    ⟨fun ⟨a,b⟩ => ⟨a,b⟩, fun h => ⟨h.mode,h.width⟩⟩

theorem provider_mode_iff (linked : Storage g) :
    Accepts g (ref "foreign-mode") ws ↔ ∃ m, ws = Header.providerMode m := by
  rw [reference linked.mode,modeRule,choice,sequence]
  simp only [keyword,optional,choice,literal_iff]
  constructor
  · rintro (⟨_,_,rfl,mode,_,rfl,no⟩ | ⟨_,rfl,rfl⟩)
    · rcases mode with rfl | rfl <;> rcases no with rfl | ⟨_,rfl,rfl | rfl | rfl | rfl⟩
      · exact ⟨.localCall,rfl⟩
      · exact ⟨.noescape,rfl⟩
      · exact ⟨.noescape false true,rfl⟩
      · exact ⟨.defaultFP false,rfl⟩
      · exact ⟨.savedFP false,rfl⟩
      · exact ⟨.threadSafe,rfl⟩
      · exact ⟨.noescape true,rfl⟩
      · exact ⟨.noescape true true,rfl⟩
      · exact ⟨.defaultFP true,rfl⟩
      · exact ⟨.savedFP true,rfl⟩
    · exact ⟨.transport,rfl⟩
  · rintro ⟨m,rfl⟩
    cases m with
    | localCall => exact .inl ⟨[],_,rfl,.inl rfl,_,rfl,.inl rfl⟩
    | threadSafe => exact .inl ⟨["threadsafe"],_,rfl,.inr rfl,_,rfl,.inl rfl⟩
    | noescape threadsafe ambient =>
      cases threadsafe <;> cases ambient
      · exact .inl ⟨[],_,rfl,.inl rfl,_,rfl,.inr ⟨_,rfl,.inl rfl⟩⟩
      · exact .inl ⟨[],_,rfl,.inl rfl,_,rfl,.inr ⟨_,rfl,.inr (.inl rfl)⟩⟩
      · exact .inl ⟨["threadsafe"],_,rfl,.inr rfl,_,rfl,.inr ⟨_,rfl,.inl rfl⟩⟩
      · exact .inl ⟨["threadsafe"],_,rfl,.inr rfl,_,rfl,.inr ⟨_,rfl,.inr (.inl rfl)⟩⟩
    | defaultFP threadsafe =>
      cases threadsafe
      · exact .inl ⟨[],_,rfl,.inl rfl,_,rfl,.inr ⟨_,rfl,.inr (.inr (.inl rfl))⟩⟩
      · exact .inl ⟨["threadsafe"],_,rfl,.inr rfl,_,rfl,.inr ⟨_,rfl,.inr (.inr (.inl rfl))⟩⟩
    | savedFP threadsafe =>
      cases threadsafe
      · exact .inl ⟨[],_,rfl,.inl rfl,_,rfl,.inr ⟨_,rfl,.inr (.inr (.inr rfl))⟩⟩
      · exact .inl ⟨["threadsafe"],_,rfl,.inr rfl,_,rfl,.inr ⟨_,rfl,.inr (.inr (.inr rfl))⟩⟩
    | transport => exact .inr ⟨_,rfl,rfl⟩

theorem table_width_iff (linked : Storage g) :
    Accepts g (ref "table-width") ws ↔ ∃ name w, ws = [name] ∧ tableWidth name = .ok w := by
  rw [reference linked.width]
  simp only [widthRule,choice,literal_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_,_,rfl,rfl⟩
  · rintro ⟨name,w,rfl,h⟩
    rcases Physical.Tables.width_iff.mp h with rfl | ⟨rfl,_⟩
    · cases w <;> simp [Physical.Tables.spelling]
    · simp

end ViveProofs.CoreSyntax.Ebnf
