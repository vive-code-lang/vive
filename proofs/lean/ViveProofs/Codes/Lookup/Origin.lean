-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Correct
import Vive.Compiler.Load

namespace ViveProofs.Codes.Lookup

open Vive.Core

open Vive Source
open Vive.Surface.Frame (CodeGroup)

def ended (line : String) : Bool := !line.front.isWhitespace && Source.tokens line == ["end"]

/-- Capture the original vocabulary block at a zero-based source row.
    Columns contribute their row names to the vocabulary. -/
def document (path text : String) (index : Nat) : Source.Declaration :=
  let lines := text.splitOn "\n"
  let body := ((lines.drop (index+1)).takeWhile (!ended ·)).zipIdx (index+2)
  let doc : Source.Declaration := {
    header := ⟨index+1, .text (Source.tokens lines[index]!), some path, 1⟩
    body := (body.filterMap fun (raw,n) => do
      let xs := Source.tokens raw
      guard (!xs.isEmpty)
      return ⟨n, .text xs, some path, 1⟩).toArray
  }
  Vive.Surface.Frame.CodeColumns.vocabulary doc

def qualified (text : String) (index : Nat) (op : String) : Option String := do
  let prev := ((text.splitOn "\n").take index).reverse
  let some row := prev.find? (fun s => Source.Bodies.isNamespace s.toSubstring) | return op
  return (← (Source.Bodies.namespacePrefix "" 0 row.toSubstring).toOption) ++ op

def header? : List String → Option (String × String)
  | ["codes",family,"lookup",name] => some (family,name)
  | ["codes",family,"c",_,"lookup",name] => some (family,name)
  | _ => none

theorem header_iff {family name : String} : header? xs = some (family,name) ↔
    xs = ["codes",family,"lookup",name] ∨ ∃ symbol, xs = ["codes",family,"c",symbol,"lookup",name] := by
  constructor
  · intro h
    unfold header? at h
    split at h <;> try contradiction
    · cases Option.some.inj h
      exact .inl rfl
    · cases Option.some.inj h
      exact .inr ⟨_,rfl⟩
  · rintro (rfl|⟨_,rfl⟩) <;> simp [header?]

structure Origin (files : Source.Files) (q : CheckedProc) where
  text : String
  index : Nat
  family : String
  name : String
  group : CodeGroup
  original : files.sourceTexts.lookup q.decl.origin = some text
  location : q.decl.location = s!"{q.decl.origin}:{index+1}"
  closed : ((text.splitOn "\n").drop (index+1)).any ended
  header : header? (document q.decl.origin text index).header.words = some (family,name)
  sourceName : qualified text index name = some q.decl.sourceName
  indexed : Group group (names (document q.decl.origin text index).body)

def Origin.tokens (d : Origin files q) := names (document q.decl.origin d.text d.index).body

def origin? (files : Source.Files) (q : CheckedProc) : Option (Origin files q) := do
  match found : files.sourceTexts.lookup q.decl.origin with
  | none => none
  | some text =>
    let number ← (q.decl.location.splitOn ":").getLast?.bind String.toNat?
    let index := number-1
    let doc := document q.decl.origin text index
    match h : header? doc.header.words, read : CodeGroup.read doc.header doc.body with
    | some (family,name), .ok group =>
      if loc : q.decl.location = s!"{q.decl.origin}:{index+1}" ∧
          ((text.splitOn "\n").drop (index+1)).any ended ∧ qualified text index name = some q.decl.sourceName then
        return ⟨text,index,family,name,group,found,loc.1,loc.2.1,h,loc.2.2,read_sound read⟩
      none
    | _,_ => none

end ViveProofs.Codes.Lookup
