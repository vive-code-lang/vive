-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup

/-! The vocabulary, lookup selector and closing row of a source block. -/
namespace ViveProofs.Codes.Lookup
open Vive

def ended (line : String) : Bool := !line.front.isWhitespace && Source.tokens line == ["end"]

def boundary (layout : Bool) (line : String) := Source.codeBoundary layout line.toSubstring

/-- Capture the original vocabulary block at a zero-based source row. -/
def document (path text : String) (index : Nat) : Source.Declaration :=
  let lines := text.splitOn "\n"
  let types := Thunk.mk fun _ => Surface.Frame.ColumnTypes.preceding lines.toArray index
  let words := Surface.Frame.Codes.namedMacro (Source.catalogWords lines[index]!.toSubstring)
  let rows := fun (layout : Bool) =>
    let body := ((lines.drop (index+1)).takeWhile (!boundary layout ·)).zipIdx (index+2)
    body.filterMap fun (raw,n) => do
      let xs := Source.tokens raw
      guard (!xs.isEmpty)
      return (⟨n, .text xs, some path, 1⟩ : Source.Line)
  let vocabulary := Surface.Frame.CodeLookup.vocabulary path index words (fun layout => (rows layout).toArray)
  { exported := Source.RowHead.begins lines[index]!.toSubstring ["pub"]
    header := ⟨index+1, .text words, some path, 1⟩
    body := Surface.Frame.CodeColumns.complete (Surface.Frame.ColumnTypes.capture types vocabulary) }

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

end ViveProofs.Codes.Lookup
