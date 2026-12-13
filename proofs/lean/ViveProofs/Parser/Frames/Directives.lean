-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Data
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Parser.Operands.Calls
import ViveProofs.Parser.Declarations.Collect

/-! Physical directives carry their exact source sites. File imports
    decode quoted paths, table rows contain the supplied operands, and
    an assembly line preserves its decoded text following the bar. -/
namespace ViveProofs.Parser.Frames.Directives
open Vive.Surface (Cursor Token)
open Vive.Surface.Frame
open Vive.Source (Line Declaration)
open Operands (Operand Words operand_iff arguments_segment_iff)
open Declarations (Series manyWhile_iff)

def decoded (raw x : String) :=
  raw.front = '"' ∧ ∃ bytes : Array UInt8, Grammar.ByteLiterals.Literal raw bytes.toList ∧
    String.fromUTF8! ⟨bytes⟩ = x

theorem string_iff : Reads (Data.stringValue head raw) s x t ↔ decoded raw x ∧ s = t := by
  unfold Data.stringValue Vive.Source.PathLiteral.quoted decoded
  simp only [←Grammar.ByteLiterals.decode_iff]
  by_cases text : raw.front = '"'
  · cases Vive.Core.ByteLiterals.decode raw <;> simp [text,Except.map]
  · simp [text]

def pathValue (raw x : String) := if raw.startsWith "\"" then decoded raw x else raw = x

theorem path_iff : Reads (Data.textWord head raw) s x t ↔ pathValue raw x ∧ s = t := by
  unfold Data.textWord pathValue
  split <;> simp [string_iff]

inductive Alias (s : Cursor) : List String → Cursor → Prop
  | absent (no : (token s).text ≠ "as") : Alias s [] s
  | given (kw : (token s).text = "as") (name : Operand [";"] (advance s) x t) :
      Alias s ["as",x] t

theorem Alias.span (h : Alias s xs t) : Span s t := by
  cases h with
  | absent => exact .refl
  | given _ name => exact Span.advance.trans name.span

def line (file : Option String) (s : Cursor) (words : List String) : Line :=
  ⟨(token s).line,words,file,(token s).column⟩

inductive FileImport (file : Option String) (s : Cursor) : Declaration → Cursor → Prop
  | decl (name : Operand ["as",";"] (advance s) raw u) (dep : pathValue raw x)
      (alias : Alias u names v) (stop : (token v).text = ";") :
      FileImport file s {header := line file s (["import",x] ++ names)} (advance v)

theorem file_iff : Reads (Data.fileImport file) s d t ↔ FileImport file s d t := by
  simp [Data.fileImport,operand_iff,path_iff,accept_bind,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,name,x,dep,⟨no,stop,rfl,rfl⟩ | ⟨kw,_,_,id,stop,rfl,rfl⟩⟩
    · exact .decl name dep (.absent no) stop
    · exact .decl name dep (.given kw id) stop
  · rintro ⟨name,dep,alias,stop⟩
    refine ⟨_,_,name,_,dep,?_⟩
    cases alias with
    | absent no => exact .inl ⟨no,stop,rfl,rfl⟩
    | given kw id => exact .inr ⟨kw,_,_,id,stop,rfl,rfl⟩

theorem FileImport.span (h : FileImport file s d t) : Span s t := by
  cases h with | decl name _ alias => exact ((Span.advance.trans name.span).trans alias.span).trans .advance

def fields (op : String) (args values : List String) : Prop :=
  match op,args with
  | "import",[raw] => ∃ x, pathValue raw x ∧ values = [x]
  | _,_ => args = values

def HeaderArgs (op : String) (s : Cursor) (xs : List String) (t : Cursor) : Prop :=
  ∃ args, Words s args t ∧ fields op args xs

theorem fields_iff : Reads (Data.operands head op) s xs t ↔ HeaderArgs op s xs t := by
  unfold Data.operands HeaderArgs
  rw [reads_bind]
  apply exists_congr
  intro args
  simp only [arguments_segment_iff,fields]
  split <;> simp [path_iff,eq_comm,and_assoc,exists_and_left]
  constructor
  · rintro ⟨u,args,dep,path,rfl,rfl⟩
    exact ⟨args,dep,path,rfl⟩
  · rintro ⟨args,dep,path,rfl⟩
    exact ⟨_,args,dep,path,rfl,rfl⟩

def content (op tag : String) (args words : List String) : Prop :=
  match op,tag,args with
  | "table","row",_ => args = words
  | "asm","assembly",[raw] => ∃ x, decoded raw x ∧ words = ["|",x]
  | _,_,_ => tag :: args = words

theorem content_iff : Reads (Data.rowWords head op tag args) s xs t ↔ content op tag args xs ∧ s = t := by
  unfold Data.rowWords content
  split <;> simp [string_iff,eq_comm,and_assoc,exists_and_left]
  simp [and_left_comm,and_comm,and_assoc,exists_and_left,exists_and_right]

private def Leaf (s : Cursor) (x : Token) (t : Cursor) := token s = x ∧ advance s = t

private theorem leaf_iff : Reads Vive.Surface.take s x t ↔ Leaf s x t := reads_take

inductive Head : Bool → Cursor → String × List String → Cursor → Prop
  | one (id : Operand ["("] s tag u) : Head false s (tag,[]) u
  | grouped (labels : Array Token)
      (members : Series (fun c => Vive.Identifier.valid (token c).text) Leaf (advance s) labels.toList u)
      (stop : (token u).text = ")") :
      Head true s ("(",labels.toList.map Token.text ++ [")"]) (advance u)

private theorem head_iff : Reads (Data.rowHead grouped) s key u ↔ Head grouped s key u := by
  cases grouped
  · simp [Data.rowHead,operand_iff]
    constructor
    · rintro ⟨_,tag,rfl⟩; exact .one tag
    · intro ok; cases ok with | one tag => exact ⟨_,tag,rfl⟩
  · simp [Data.rowHead,manyWhile_iff leaf_iff,and_assoc,exists_and_left]
    constructor
    · rintro ⟨labels,_,members,stop,rfl,rfl⟩; exact .grouped labels members stop
    · intro ok; cases ok with | grouped labels members stop => exact ⟨labels,_,members,stop,rfl,rfl⟩

theorem Head.span (h : Head b s label t) : Span s t := by
  cases h with
  | one id => exact id.span
  | grouped _ members _ =>
    have leaf : ∀ {s x u}, Leaf s x u → Span s u := fun h => h.2 ▸ .advance
    have first : Span s (advance s) := .advance
    exact (first.trans (members.span leaf)).trans .advance

inductive Row (file : Option String) (op : String) (s : Cursor) : Line → Cursor → Prop
  | row (id : Head (op == "codes" && (token s).text == "(") s tag u) (args : Words u xs v)
      (stop : (token v).text = ";") (data : content op tag.1 (tag.2 ++ xs) words) :
      Row file op s (line file s words) (advance v)

theorem row_iff : Reads (Data.row file op) s l t ↔ Row file op s l t := by
  simp [Data.row,head_iff,arguments_segment_iff,content_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,_,tag,_,_,args,stop,_,words,rfl,rfl⟩
    exact .row tag args stop words
  · rintro ⟨tag,args,stop,words⟩
    exact ⟨_,_,_,tag,_,_,args,stop,_,words,rfl,rfl⟩

theorem Row.span (h : Row file op s l t) : Span s t := by
  cases h with | row tag args => exact (tag.span.trans args.span).trans .advance

inductive Block (file : Option String) (op : String) (s : Cursor) : Array Line → Cursor → Prop
  | absent (stop : (token s).text = ";") : Block file op s #[] (advance s)
  | rows (left : (token s).text = "{")
      (rows : Series (fun c => (token c).text ≠ "}") (Row file op) (advance s) lines.toList u)
      (right : (token u).text = "}") : Block file op s lines (advance u)

theorem block_iff : Reads (Data.body file op) s lines t ↔ Block file op s lines t := by
  simp [Data.body,accept_bind,manyWhile_iff row_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨_,left,_,_,rows,right,rfl,rfl⟩ | ⟨stop,rfl,rfl⟩)
    · exact .rows left rows right
    · exact .absent stop
  · intro h
    cases h with
    | absent stop => exact .inr ⟨stop,rfl,rfl⟩
    | rows left rows right => exact .inl ⟨by simp [left],left,_,_,rows,right,rfl,rfl⟩

theorem Block.span (h : Block file op s lines t) : Span s t := by
  cases h with
  | absent => exact .advance
  | rows _ rows => exact (Span.advance.trans (rows.span (fun r => r.span))).trans .advance

def ungroupedImport (s : Cursor) := (token s).text = "import" ∧ (token s 1).text ≠ "("

inductive Directive (file : Option String) (modifier : List String) (s : Cursor) : Declaration → Cursor → Prop
  | dep (detected : ungroupedImport s) (spec : FileImport file s d t) : Directive file modifier s d t
  | formed (other : ¬ungroupedImport s) (tag : Operand ["("] s op u)
      (args : HeaderArgs op u xs v) (body : Block file op v lines t) :
      Directive file modifier s {
        header := line file s (Vive.Surface.Frame.TypeNames.dataNotation (modifier ++ op :: xs)),
        body := if op = "codes" ∨ op = "table" then Vive.Surface.Frame.ColumnTypes.annotate {} lines else lines} t

theorem declaration_iff : Reads (Data.dataDeclaration file modifier) s d t ↔ Directive file modifier s d t := by
  simp [Data.dataDeclaration,reads_ite,file_iff,operand_iff,fields_iff,block_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨kw,no,dep⟩ | ⟨other,_,_,tag,_,_,args,_,body,rfl⟩)
    · exact .dep ⟨kw,no⟩ dep
    · exact .formed (by simpa [ungroupedImport] using other) tag args body
  · intro h
    cases h with
    | dep kw spec => exact .inl ⟨kw.1,kw.2,spec⟩
    | formed other tag args body => exact .inr ⟨by simpa [ungroupedImport] using other,_,_,tag,_,_,args,_,body,rfl⟩

theorem Directive.span (h : Directive file modifier s d t) : Span s t := by
  cases h with
  | dep _ spec => exact spec.span
  | formed _ tag args body => obtain ⟨_,args,_⟩ := args; exact (tag.span.trans args.span).trans body.span

theorem Directive.raw (h : Directive file mods s d t) : d.procedure = none := by
  cases h with
  | dep _ ent => cases ent; rfl
  | formed => rfl

end ViveProofs.Parser.Frames.Directives
