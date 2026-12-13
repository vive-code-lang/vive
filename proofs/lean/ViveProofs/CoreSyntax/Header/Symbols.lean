-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Prefix
import ViveProofs.Text.Qualified

namespace ViveProofs.CoreSyntax.Header
open Grammar.Lexical (Subsequent)

def Symbol (text : String) :=
  Name text ∨ ∃ name, text = "#`" ++ name ∧ Name name

theorem mark (name : String) : Vive.SourceSlots.marked ("#`" ++ name) ∧ ("#`" ++ name).drop 2 = name := by
  constructor
  · rw [Vive.SourceSlots.marked,Bool.and_eq_true,Text.front_iff _ '#' (by decide),Text.startsWith_iff]
    exact ⟨by simp [String.toList,String.data_append],name.toList,by simp [String.toList,String.data_append]⟩
  · apply String.ext
    simp [Text.drop_eq,String.data_append]

theorem marked (s : String) : Vive.SourceSlots.marked s ↔ s = "#`" ++ s.drop 2 := by
  constructor
  · intro h
    obtain ⟨rest,head⟩ := (Text.startsWith_iff s _).mp (Bool.and_eq_true_iff.mp h).2
    apply String.ext
    rw [String.data_append,Text.drop_eq]
    change s.toList = "#`".toList ++ s.toList.drop 2
    rw [head]
    rfl
  · intro eq
    exact (congrArg Vive.SourceSlots.marked eq).trans (mark (s.drop 2)).1

theorem Name.unlinked (h : Name s) : Vive.SourceSlots.marked s = false := by
  apply Bool.eq_false_iff.mpr
  intro key
  have bad := h.excludes (c := '#') (by unfold Subsequent Grammar.Lexical.Initial; decide)
  rw [(marked s).mp key] at bad
  simp [String.toList,String.data_append] at bad

private theorem marked_tail (h : Vive.SourceSlots.marked s) :
    Text.Suffix s 2 (s.drop 2).toList :=
  ⟨['#','`'],(marked s).mp h,rfl⟩

private theorem symbol_spelling : Vive.SourceSlots.symbol s ↔ Name (Vive.SourceSlots.spelling s) := by
  unfold Vive.SourceSlots.symbol Vive.SourceSlots.symbolEnd? Vive.SourceSlots.spelling
  split
  · next h => exact Grammar.Lexical.name_at (marked_tail h)
  · exact Grammar.Lexical.name_at (Text.Suffix.start s)

theorem symbol_prefix (found : Vive.SourceSlots.symbolEnd? s = some stop) :
    ∃ head tail, s.toList = head ++ tail ∧ stop = Text.width head ∧ Symbol (String.mk head) := by
  unfold Vive.SourceSlots.symbolEnd? at found
  split at found
  · next h =>
    obtain ⟨xs,tail,chars,width,name⟩ := Grammar.Lexical.prefix_name (marked_tail h) found
    have eq : s.toList = ['#','`'] ++ (s.drop 2).toList := congrArg String.toList ((marked s).mp h)
    refine ⟨['#','`'] ++ xs,tail,by rw [eq,chars,List.append_assoc],?_,.inr ⟨String.mk xs,rfl,name⟩⟩
    rw [Text.width_append]
    exact width
  · obtain ⟨head,tail,chars,width,name⟩ := Grammar.Lexical.prefix_name (Text.Suffix.start s) found
    exact ⟨head,tail,chars,by simpa using width,.inl name⟩

theorem symbol_iff : Vive.SourceSlots.symbol s ↔ Symbol s := by
  rw [symbol_spelling]
  constructor
  · unfold Vive.SourceSlots.spelling
    split
    · next h => exact fun name => .inr ⟨_,(marked s).mp h,name⟩
    · exact Or.inl
  · rintro (h | ⟨n,rfl,h⟩)
    · simpa [Vive.SourceSlots.spelling,h.unlinked] using h
    · simpa [Vive.SourceSlots.spelling,(mark n).1,(mark n).2] using h

theorem declaration_iff : Vive.SourceSlots.declaration text = .ok name ↔ Symbol text ∧ name = text := by
  rw [←symbol_iff,symbol_spelling]
  have read : Vive.SourceSlots.declaration text =
      (Vive.SourceSlots.identifier (Vive.SourceSlots.spelling text) >>= fun _ => .ok text) := by
    unfold Vive.SourceSlots.declaration
    cases Vive.SourceSlots.identifier (Vive.SourceSlots.spelling text) <;> rfl
  rw [read,bind_iff]
  simp [identifier_iff,Name,eq_comm (a:=name)]

theorem Symbol.excludes (h : Symbol name) (bad : ¬ Subsequent c true) (ne : c ∉ ['#','`']) : c ∉ name.toList := by
  rcases h with name | ⟨key,rfl,name⟩
  · exact name.excludes bad
  have no : c ≠ '#' ∧ c ≠ '`' := by simpa using ne
  simpa [String.toList,String.data_append,no.1,no.2] using name.excludes bad

theorem Symbol.lexical_iff (h : Symbol s) : Name s ↔ Vive.SourceSlots.marked s = false := by
  refine ⟨Name.unlinked,?_⟩
  rcases h with name | ⟨key,rfl,_⟩
  · exact fun _ => name
  · simp [(mark key).1]

theorem Symbol.noIssuer (h : Symbol s) : '@' ∉ s.toList :=
  h.excludes (by unfold Subsequent Grammar.Lexical.Initial; decide) (by decide)

theorem Symbol.nonempty (h : Symbol s) : s ≠ "" := by
  rintro rfl
  exact (by decide : ¬Vive.SourceSlots.symbol "") (symbol_iff.mpr h)

def ColumnKey (n owner field : String) :=
  n = owner ++ "." ++ field ∧ Symbol owner ∧ Grammar.Lexical.Name field

theorem ColumnKey.components (h : ColumnKey n owner field) :
    Vive.Identifier.qualified n = some (owner,field) :=
  Text.qualified_iff.mpr ⟨h.1, h.2.2.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)⟩

theorem ColumnKey.unique (h : ColumnKey n owner field) (k : ColumnKey n root label) :
    (owner,field) = (root,label) := Option.some.inj (h.components.symm.trans k.components)

theorem ColumnKey.not_symbol (h : ColumnKey n owner field) (plain : Symbol n) : False := by
  have no := plain.excludes (c := '.') (by unfold Subsequent Grammar.Lexical.Initial; decide) (by decide)
  cases (Text.unqualified no).symm.trans h.components

theorem ColumnKey.not_plain (h : ColumnKey n owner field) (plain : Name n) : False :=
  h.not_symbol (.inl plain)

theorem columnName_iff : Vive.SourceSlots.columnName s = true ↔ ∃ owner field, ColumnKey s owner field := by
  unfold Vive.SourceSlots.columnName
  constructor
  · intro test
    cases e : Vive.Identifier.qualified s with
    | none => simp [e] at test
    | some pair =>
      obtain ⟨root,key⟩ := pair
      simp only [e,Option.any,Bool.and_eq_true,symbol_iff,Grammar.Lexical.name_iff] at test
      exact ⟨root,key,(Text.qualified_iff.mp e).1,test⟩
  · rintro ⟨root,key,h⟩
    simp only [h.components,Option.any,Bool.and_eq_true,symbol_iff,Grammar.Lexical.name_iff]
    exact h.2

end ViveProofs.CoreSyntax.Header
