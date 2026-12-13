-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import ViveProofs.CoreSyntax.Header.Foreign
import ViveProofs.CoreSyntax.Unicode.Lines

/-! Declaration dispatch on the physical source words. The procedure
    index can also supply a structured signature from earlier expansion.
    That path uses the stored procedure directly. -/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source

theorem Foreign.prefix_ (h : Foreign words b) : ∃ tail, words = "foreign" :: tail := by
  cases h with
  | region head _ => exact ⟨_,head⟩
  | provider head _ =>
    cases head <;> exact ⟨_,rfl⟩

theorem Ordinary.normal (h : Ordinary words p) : words.head? ≠ some "foreign" := by
  obtain ⟨_,_,head,_⟩ := h
  rcases head with rfl | rfl | rfl <;> simp

def ProcedureGrammar (words : List String) (p : Procedure) :=
  Ordinary words p ∨ ∃ b, Foreign words b ∧ b.procedure = p

def Declared (source : List String) (p : Procedure) :=
  ∃ words, Visible source words ∧ ProcedureGrammar words p

def Kind (words : List String) :=
  ∃ kind tail, words = kind :: tail ∧ kind ∈ ["proc","foreign","method","asm"]

theorem ProcedureGrammar.kind (h : ProcedureGrammar words p) : Kind words := by
  rcases h with ⟨_,_,head,_⟩ | ⟨_,provider,_⟩
  · rcases head with rfl | rfl | rfl <;> exact ⟨_,_,rfl,by simp⟩
  · obtain ⟨_,rfl⟩ := provider.prefix_
    exact ⟨_,_,rfl,by simp⟩

theorem Declared.spelled (h : Declared (visibleHeader ws) p) :
    sourceHeader (visibleHeader ws) = ws := by
  apply source_header
  obtain ⟨_,mark,body⟩ := h
  obtain ⟨tag,tail,shape,allowed⟩ := body.kind
  have kw : tag ≠ "private" := by intro e; simp [e] at allowed
  rcases mark with e | e | e <;> simp [e,shape,kw]

theorem Kind.strip (h : Kind words) (markers : Visible d.header.words words) : Declaration.words d = words := by
  obtain ⟨kind,tail,rfl,kinds⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kinds
  rcases markers with m | m | m <;> rcases kinds with rfl | rfl | rfl | rfl <;>
    simp [Declaration.words,m]

private theorem raw_iff (raw : d.procedure = none) :
    Declaration.parseProcedure d = .ok p ↔ ProcedureGrammar d.words p := by
  by_cases foreign : d.words.head? = some "foreign"
  · obtain ⟨ws,first⟩ : ∃ ws, d.words = "foreign" :: ws := by
      cases e : d.words <;> simp_all
    have provider : d.parseProcedure = (do return (← d.foreignBinding).procedure) := by
      simp only [Declaration.parseProcedure,first]
    have no : ¬Ordinary d.words p := fun h => h.normal foreign
    simp only [provider,bind_iff,foreignBinding_iff raw,pure,Except.pure,Except.ok.injEq,ProcedureGrammar,no,false_or]
  · rw [ordinary_iff foreign]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_,provider,_⟩)
      · exact h
      · obtain ⟨_,src⟩ := provider.prefix_
        rw [src] at foreign
        contradiction

theorem declared_iff (raw : d.procedure = none) :
    Declaration.parseProcedure d = .ok p ↔ Declared d.header.words p := by
  rw [raw_iff raw]
  constructor
  · exact fun h => ⟨_,declaration_visible _,h⟩
  · rintro ⟨_,markers,body⟩
    rwa [body.kind.strip markers]

private theorem probe (ws : List String) :
    ws.head?.any (["proc","foreign","method","asm"].contains ·) ↔ Kind ws := by
  cases ws <;> simp [Kind]

theorem procedure_some_iff : Declaration.procedure? d = .ok (some p) ↔
    d.procedure = some p ∨ (d.procedure = none ∧ Declared d.header.words p) := by
  cases cached : d.procedure with
  | some p => simp [Declaration.procedure?,cached,pure,Except.pure]
  | none =>
    simp only [Declaration.procedure?,cached]
    split <;> rename_i recognized <;> rw [probe] at recognized
    · simp [recognized,bind_iff,pure,Except.pure,declared_iff cached]
    · have no : ¬Declared d.header.words p := by
        rintro ⟨words,markers,body⟩
        rw [body.kind.strip markers] at recognized
        exact recognized body.kind
      simp [recognized,no,bind,Except.bind,pure,Except.pure]

theorem procedure_none_iff : Declaration.procedure? d = .ok none ↔ d.procedure = none ∧ ¬Kind d.words := by
  cases cached : d.procedure with
  | some p => simp [Declaration.procedure?,cached,pure,Except.pure]
  | none =>
    simp only [Declaration.procedure?,cached]
    split <;> rename_i recognized <;> rw [probe] at recognized <;> simp [recognized,bind_iff,pure,Except.pure]

/-- A physical declaration at the start of these source characters.
    Visibility is determined by its first token. -/
def SourceHeader (source : List Char) (p : Procedure) (private_ : Bool) :=
  ∃ part rest words, Unicode.FirstLine source part rest ∧ Unicode.Sentence part words ∧
    Declared (visibleHeader words) p ∧ private_ = ((visibleHeader words).head? == some "private")

theorem parse_source_iff (raw : d.procedure = none) (cursor : Text.Suffix text first source)
    (input : d.header.words = visibleHeader (lineTokens ⟨text,⟨first⟩,⟨lineEnd text first⟩⟩)) :
    (Declaration.parseProcedure d = .ok p ∧ d.isPrivate = private_) ↔ SourceHeader source p private_ := by
  rw [declared_iff raw, Declaration.isPrivate, input]
  constructor
  · rintro ⟨header,rfl⟩
    obtain ⟨part,rest,first,lex⟩ := (Unicode.lineWords_iff cursor).mp rfl
    exact ⟨part,rest,_,first,lex,header,rfl⟩
  · rintro ⟨part,rest,words,first,lex,header,rfl⟩
    rw [(Unicode.lineWords_iff cursor).mpr ⟨part,rest,first,lex⟩]
    exact ⟨header,rfl⟩

end ViveProofs.CoreSyntax.Header
