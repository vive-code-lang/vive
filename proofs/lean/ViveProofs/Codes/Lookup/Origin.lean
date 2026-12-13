-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Document
import ViveProofs.Codes.Lookup.Labels
import Vive.Core.IR.Program
import Vive.Source.Module.Files
import ViveProofs.Parser.Layout.Retained.Scope

namespace ViveProofs.Codes.Lookup

open Vive Core Source
open Vive.Surface.Frame.CodeColumns (vocabulary)
open Vive.Surface.Frame (CodeGroup)

open Parser.Layout.Retained (prefixAt? prior preceding_prefix)

/-- Namespace selection uses the original file's visible directives. -/
def qualified (text : String) (index : Nat) (op : String) : Option String :=
  let visible := (Vive.Source.Comments.inspect text).render text
  (prefixAt? visible (index+1)).map (· ++ op)

theorem qualified_scope (h : Vive.Compiler.Correspondence.LogicalSource.preceding schemas env file
    sites (prior ((Vive.Source.Comments.inspect text).render text) (index+1)) = .ok scope) :
    qualified text index op = some (scope.qualifier ++ op) := by
  rw [qualified,preceding_prefix h]; rfl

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
