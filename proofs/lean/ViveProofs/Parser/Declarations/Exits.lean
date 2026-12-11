-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Coverage
import ViveProofs.Parser.Declarations.Names

/-! Interface exits are absent or comprise one success and one refusal
edge in authored order. Each edge carries a tag, live names and their
projection into the constructor payload. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Token ExitDecl)
open Vive.Surface.Parser (parseExit parseExits)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref optional)
local infixr:60 " ⋅ " => Rule.seq

def Edge (name : String) : Prop := name = "ok" ∨ name = "err"

inductive Exit (s : Cursor) : ExitDecl → Cursor → Prop
  | build (edge : Edge (token s).text) (live : NameGroup (advance s) ls u)
      (eq : (token u).text = "=") (tag : LocatedName (advance u) name v) (payload : NameGroup v ps t)
      (coverage : Covers ls ps) : Exit s ⟨token s,ls,name,ps⟩ t

inductive Exits (s : Cursor) : Array ExitDecl → Cursor → Prop
  | omitted (no : (token s).text ≠ "exits") : Exits s #[] s
  | pair (start : (token s).text = "exits") (first : Exit (advance s) a u)
      (comma : (token u).text = ",") (second : Exit (advance u) b t)
      (distinct_ : a.edge.text ≠ b.edge.text) : Exits s #[a,b] t

private theorem different {old : Option Token} :
    old.any (·.text == word) = false ↔ old.map (·.text) ≠ some word := by
  cases old <;> simp

theorem exit_iff : Reads (parseExit previous) s out t ↔
    Exit s out t ∧ previous.map (·.text) ≠ some out.edge.text := by
  simp [parseExit, locatedName_iff, -reads_identifier, optionalNames_iff, reads_ite,
    different, covers_iff, and_assoc, exists_and_left]
  constructor
  · rintro ⟨head,fresh,ls,u,live,eq,name,v,tag,ps,w,payload,cover,rfl,rfl⟩
    exact ⟨.build head live eq tag payload cover,fresh⟩
  · rintro ⟨⟨head,live,eq,tag,payload,cover⟩,fresh⟩
    exact ⟨head,fresh,_,_,live,eq,_,_,tag,_,_,payload,cover,rfl,rfl⟩

theorem exits_iff : Reads parseExits s xs t ↔ Exits s xs t := by
  simp [parseExits, exit_iff, and_assoc, exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,x,u,a,comma,y,b,diff,rfl⟩)
    · exact .omitted no
    · exact .pair kw a comma b diff
  · intro h
    cases h with
    | omitted no => exact .inl ⟨no,rfl,rfl⟩
    | pair kw a comma b diff => exact .inr ⟨kw,_,_,a,comma,_,b,diff,rfl⟩

theorem Exit.span (h : Exit s e t) : Span s t := by
  obtain ⟨_,live,_,tag,payload,_⟩ := h
  exact (((Span.advance.trans live.span).trans .advance).trans tag.span).trans payload.span

theorem Exits.span (h : Exits s xs t) : Span s t := by
  cases h with
  | omitted => exact .refl
  | pair _ a _ b => exact ((Span.advance.trans a.span).trans .advance).trans b.span

theorem Exit.edge (h : Exit s e t) : Edge e.edge.text := by cases h; assumption

theorem Exit.coverage (h : Exit s e t) : Covers e.live e.payload := by cases h; assumption

theorem Exits.edges (h : Exits s xs t) : xs = #[] ∨
    xs.toList.map (·.edge.text) = ["ok","err"] ∨ xs.toList.map (·.edge.text) = ["err","ok"] := by
  cases h with
  | omitted => exact .inl rfl
  | pair _ a _ b diff =>
    rcases a.edge with e | e <;> rcases b.edge with f | f <;> simp_all

private def exitShape (edge : String) := literal edge ⋅ groupShape ⋅ literal "=" ⋅ Rule.token "IDENT" ⋅ groupShape

def exitShapes : Rules := [("package-exit",exitShape "ok"),("package-exit",exitShape "err")]

def exitsShape := optional (literal "exits" ⋅ ref "package-exit" ⋅ literal "," ⋅ ref "package-exit")

theorem Exit.syntax (h : Exit s x t) (rules : Supplies g exitShapes) (plain : PlainNames s) :
    Syntax g (ref "package-exit") s t := by
  obtain ⟨edge,live,eq,name,payload,_⟩ := h
  have after := (plain.advance.span live.span).advance
  have content : Syntax g (exitShape (token s).text) s t :=
    (Syntax.literal rfl).seq ((live.syntax plain.advance).seq
      ((Syntax.literal eq).seq ((name.syntax after).seq (payload.syntax (after.span name.span)))))
  exact content.grant (rules _ _ (by rcases edge with e | e <;> simp [exitShapes,e]))

theorem Exits.syntax (h : Exits s xs t) (rules : Supplies g exitShapes) (plain : PlainNames s) :
    Syntax g exitsShape s t := by
  cases h with
  | omitted => exact .absent
  | pair kw a comma b _ =>
    exact ((Syntax.literal kw).seq ((a.syntax rules plain.advance).seq
      ((Syntax.literal comma).seq (b.syntax rules (plain.advance.span a.span).advance)))).present

end ViveProofs.Parser.Declarations
