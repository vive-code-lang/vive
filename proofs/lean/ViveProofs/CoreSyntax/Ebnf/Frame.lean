-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.FrameSequence

/-! The complete maintained frame production matches the physical
    declaration shape, including the closing marker. Checked schemas
    also satisfy the state, exposure and uniqueness conditions. -/
namespace ViveProofs.CoreSyntax.Ebnf.FrameRules
open Grammar (Rule)
open Grammar.Rule (literal token ref many)
open Vive.Source (Declaration Module)
open Header (Name)
local infixr:60 " ⋅ " => Rule.seq

def Shape (n : String) (fields : List String) (rows : List (List String)) :=
  Name n ∧ fields ≠ [] ∧ (∀ f ∈ fields, Place f) ∧ ∀ row ∈ rows, Line row

def printed (row : List String) := row ++ ["\n"]

def block (rows : List (List String)) := ["\n"] ++ rows.flatMap printed ++ ["end","\n"]

def text (name : String) (fields : List String) (rows : List (List String)) :=
  ["frame",name] ++ fields.flatMap unpack ++ block rows

private abbrev body := token "NL" ⋅ many (ref "frame-clause") ⋅ literal "end" ⋅ token "NL"

private theorem block_iff (r : FrameRules g) :
    Accepts g body ws ↔ ∃ rows : List (List String), (∀ row ∈ rows, Line row) ∧ ws = block rows := by
  have lines {ws} : Accepts g (many (ref "frame-clause")) ws ↔
      ∃ rows : List (List String), (∀ row ∈ rows, Line row) ∧ ws = rows.flatMap printed := series (fun _ => clause_iff r)
  simp only [body,sequence,newline_iff,lines,literal_iff]
  constructor
  · rintro ⟨_,_,rfl,rfl,_,_,rfl,⟨rows,ok,rfl⟩,_,_,rfl,rfl,rfl⟩
    exact ⟨rows,ok,by simp [block]⟩
  · rintro ⟨rows,valid,rfl⟩
    exact ⟨["\n"],_,rfl,rfl,rows.flatMap printed,["end","\n"],rfl,⟨rows,valid,rfl⟩,_,_,rfl,rfl,rfl⟩

private theorem header (r : FrameRules g) :
    Accepts g (ref "field" ⋅ many (ref "field") ⋅ body) ws ↔
      ∃ (fields : List String) (rows : List (List String)), fields ≠ [] ∧ (∀ f ∈ fields, Place f) ∧
        (∀ l ∈ rows, Line l) ∧ ws = fields.flatMap unpack ++ block rows := by
  have tail {ws} : Accepts g (many (ref "field")) ws ↔ ∃ fields : List String, (∀ f ∈ fields, Place f) ∧ ws = fields.flatMap unpack :=
    series (fun _ => place_iff r)
  rw [sequence]
  have rest {ws} : Accepts g (many (ref "field") ⋅ body) ws ↔
      ∃ (fields : List String) (rows : List (List String)), (∀ f ∈ fields, Place f) ∧ (∀ l ∈ rows, Line l) ∧ ws = fields.flatMap unpack ++ block rows := by
    rw [sequence]
    simp only [tail,block_iff r]
    constructor
    · rintro ⟨_,_,rfl,⟨fields,valid,rfl⟩,rows,lines,rfl⟩
      exact ⟨_,_,valid,lines,rfl⟩
    · rintro ⟨fields,rows,valid,lines,rfl⟩
      exact ⟨_,_,rfl,⟨fields,valid,rfl⟩,rows,lines,rfl⟩
  simp only [place_iff r,rest]
  constructor
  · rintro ⟨_,_,rfl,⟨f,good,rfl⟩,fs,rows,valid,lines,rfl⟩
    exact ⟨f::fs,rows,by simp,List.forall_mem_cons.mpr ⟨good,valid⟩,lines,by simp⟩
  · rintro ⟨fs,rows,ne,valid,lines,rfl⟩
    cases fs with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨good,others⟩ := List.forall_mem_cons.mp valid
      exact ⟨_,_,by simp,⟨f,good,rfl⟩,fs,rows,others,lines,rfl⟩

theorem frame_iff (r : FrameRules g) :
    Accepts g (ref "frame") ws ↔ ∃ n fs rows, Shape n fs rows ∧ ws = text n fs rows := by
  rw [reference r.decl,frameDecl,keyword]
  simp only [name_first,header r]
  constructor
  · rintro ⟨_,rfl,n,_,rfl,valid,fs,rows,ne,slots,lines,rfl⟩
    exact ⟨_,fs,rows,⟨valid,ne,slots,lines⟩,rfl⟩
  · rintro ⟨n,fs,rows,⟨valid,ne,slots,lines⟩,rfl⟩
    exact ⟨_,rfl,n,_,rfl,valid,fs,rows,ne,slots,lines,rfl⟩

def terminals (d : Declaration) :=
  match d.words with
  | "frame"::name::fs => text name fs (d.body.toList.map Vive.Source.Line.words)
  | _ => []

theorem shape (h : Schemas.Body file n fs lines f) : Shape n fs (lines.map Vive.Source.Line.words) := by
  obtain ⟨f0,start,cs,_⟩ := h
  have generated := schema_lines start.proper cs
  obtain ⟨_,members,ne,_,name_,_⟩ := start
  refine ⟨name_,?_,?_,?_⟩
  · rintro rfl; cases members; contradiction
  · intro f m
    obtain ⟨field,_,ok⟩ := members.target m
    exact ⟨field,ok⟩
  · intro w m
    obtain ⟨line,mem,rfl⟩ := List.mem_map.mp m
    exact generated line mem

theorem declaration (r : FrameRules g) (h : Schemas.Declared path d f) :
    Accepts g (ref "frame") (terminals d) := by
  obtain ⟨fs,form,_,written⟩ := h
  unfold terminals
  rw [form]
  exact (frame_iff r).mpr ⟨_,_,_,shape written,rfl⟩

def Conforms (g : Grammar.Rules) (ms : List Module) := ∀ m ∈ ms, ∀ d ∈ m.declarations.toList,
  Schemas.IsFrame d → Accepts g (ref "frame") (terminals d)

theorem conforms (r : FrameRules g) (schemas : Schemas.Collection ms fs) : Conforms g ms := by
  intro m m_ d d_ frame
  obtain ⟨_,_,_,decl⟩ := schemas.declared m_ d_ frame
  exact declaration r decl

end ViveProofs.CoreSyntax.Ebnf.FrameRules

