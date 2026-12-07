-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Labels
import Vive.Compiler.Load
import ViveProofs.Parser.Layout.Retained.Scope

namespace ViveProofs.Codes.Lookup

open Vive Core Source
open Vive.Surface.Frame.CodeColumns (vocabulary)
open Vive.Surface.Frame (CodeGroup)

def ended (line : String) : Bool := !line.front.isWhitespace && Source.tokens line == ["end"]

def boundary (layout : Bool) (line : String) := Source.codeBoundary layout line.toSubstring

/-- Capture the original vocabulary block at a zero-based source row. -/
def document (path text : String) (index : Nat) : Source.Declaration :=
  let lines := text.splitOn "\n"
  let types := Thunk.mk fun _ => Vive.Surface.Frame.ColumnTypes.preceding lines.toArray index
  let words := Vive.Surface.Frame.Codes.namedMacro (Source.tokens lines[index]!)
  let body := fun (layout : Bool) => ((lines.drop (index+1)).takeWhile (!boundary layout ·)).zipIdx (index+2)
  {
    header := ⟨index+1, .text words, some path, 1⟩
    body := Vive.Surface.Frame.CodeColumns.complete (Vive.Surface.Frame.ColumnTypes.capture types (Vive.Surface.Frame.CodeLookup.vocabulary path index words fun layout => ((body layout).filterMap fun (raw,n) => do
      let xs := Source.tokens raw
      guard (!xs.isEmpty)
      return ⟨n, .text xs, some path, 1⟩).toArray))
  }

open Parser.Layout.Retained (prefixAt? prior preceding_prefix)

/-- Namespace selection uses the original file's visible directives. -/
def qualified (text : String) (index : Nat) (op : String) : Option String :=
  (prefixAt? text (index+1)).map (· ++ op)

theorem qualified_scope (h : Vive.Compiler.Correspondence.LogicalSource.preceding schemas env file
    (Vive.Source.Comments.hidden text) (prior text (index+1)) = .ok scope) :
    qualified text index op = some (scope.qualifier ++ op) := by
  rw [qualified,preceding_prefix h]; rfl

def header? : List String → Option (String × String × Option String)
  | ["codes",family,"lookup",name] => some (family,name,none)
  | ["codes",family,"lookup",name,"by",field] => some (family,name,some field)
  | ["codes",family,"c",_,"lookup",name] => some (family,name,none)
  | ["codes",family,"c",_,"lookup",name,"by",field] => some (family,name,some field)
  | _ => none

def suffix (field : Option String) := (field.map (["by",·])).getD []

theorem header_iff {family name : String} : header? xs = some (family,name,field) ↔
    xs = ["codes",family,"lookup",name] ++ suffix field ∨
    ∃ symbol, xs = ["codes",family,"c",symbol,"lookup",name] ++ suffix field := by
  constructor
  · intro h
    unfold header? at h
    split at h <;> try contradiction
    all_goals cases Option.some.inj h
    all_goals first | exact .inl rfl | exact .inr ⟨_,rfl⟩
  · rintro (rfl|⟨_,rfl⟩) <;> cases field <;> simp [header?,suffix]

def closed (path text : String) (index : Nat) :=
  let words := (document path text index).header.words
  !(Source.catalog words matches .block) ||
    ((text.splitOn "\n").drop (index+1)).any ended

structure Origin (files : Source.Files) (q : CheckedProc) where
  text : String
  index : Nat
  family : String
  name : String
  field : Option String
  group : CodeGroup
  original : files.sourceTexts.lookup q.decl.origin = some text
  location : q.decl.location = s!"{q.decl.origin}:{index+1}"
  live : index < (text.splitOn "\n").length
  closed : Lookup.closed q.decl.origin text index
  header : header? (Vive.Source.codeParts (document q.decl.origin text index).header.words).1 = some (family,name,field)
  sourceName : qualified text index name = some q.decl.sourceName
  indexed : Group group (names (vocabulary (document q.decl.origin text index)).body)

def Origin.doc (d : Origin files q) := document q.decl.origin d.text d.index

def Origin.tokens (d : Origin files q) := names (vocabulary d.doc).body

def Origin.keys (d : Origin files q) := keysFor d.doc d.field

def origin? (files : Source.Files) (q : CheckedProc) : Option (Origin files q) := do
  match found : files.sourceTexts.lookup q.decl.origin with
  | none => none
  | some text =>
    let number ← (q.decl.location.splitOn ":").getLast?.bind String.toNat?
    let index := number-1
    let doc := document q.decl.origin text index
    match h : header? (Vive.Source.codeParts doc.header.words).1, read : CodeGroup.read doc.header (vocabulary doc).body with
    | some (family,name,field), .ok group =>
      if loc : q.decl.location = s!"{q.decl.origin}:{index+1}" ∧
          index < (text.splitOn "\n").length ∧ closed q.decl.origin text index ∧ qualified text index name = some q.decl.sourceName then
        return ⟨text,index,family,name,field,group,found,loc.1,loc.2.1,loc.2.2.1,h,loc.2.2.2,read_sound read⟩
      none
    | _,_ => none

end ViveProofs.Codes.Lookup
