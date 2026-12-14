-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module
import ViveProofs.Codes.CHeader.Rows
import ViveProofs.Codes.Lookup.Origin

namespace ViveProofs.Codes.CHeader

open Vive.Source (Declaration Module Files)
open Vive.Surface.Frame (Codes CodeGroup)
open Vive.Surface.Frame.CodeColumns (vocabulary)

def requested (words : List String) : Option (String × String) :=
  match (Vive.Source.codeParts (Vive.Source.bindCatalogName words)).1 with
  | ["codes",f,"c",sym] => some (f,sym)
  | ["codes",f,"c",sym,"lookup",_] => some (f,sym)
  | ["codes",f,"c",sym,"lookup",_,"by",_] => some (f,sym)
  | _ => none

def tokens (d : Declaration) := names (vocabulary d).body

/-- Recover the same code scope that handles the source body's numeric
    column references, including names from visible imports. -/
def scope (files : Files) (path : String) : Except String Codes := do
  let prepared ← if files.frameImports.contains path then pure files else files.bindFrameImports
  let imports := prepared.frameImports.getD path {}
  let own := prepared.preparedFrames.getD path {}
  return (Vive.Source.bodyContext (some path) imports own).codes

def declaration (path text : String) (kept : Declaration) :=
  Lookup.document path text (kept.header.number-1)

/-- Identify the requesting family at the physical row of an actual
    retained declaration in the source module. -/
structure Source (files : Files) (path symbol : String) where
  text : String
  unit : Module
  kept : Declaration
  family : String
  codes : Codes
  snapshot : files.sourceTexts.lookup path = some text
  compiled : files.moduleAt path text = .ok unit
  retained : kept ∈ unit.declarations.toList
  normalized : kept.header.words = ["codes",family,"c",symbol]
  emitted : requested (declaration path text kept).header.words = some (family,symbol)
  valid : Header family ["c",symbol]
  visible : scope files path = .ok codes

def Source.doc (s : Source files path symbol) := declaration path s.text s.kept

def source? (files : Files) (path symbol : String) : Except String (Source files path symbol) := do
  match doc : files.sourceTexts.lookup path with
  | none => throw s!"missing source '{path}'"
  | some text =>
    match loaded : files.moduleAt path text, linked : scope files path with
    | .error e,_ | _,.error e => throw e
    | .ok m,.ok env =>
      let assigned (d : Declaration) := (requested d.header.words).map Prod.snd == some symbol
      match has : m.declarations.toList.find? assigned with
      | none => throw s!"missing code macro '{symbol}' in '{path}'"
      | some d =>
        let family := d.header.words[1]!
        let raw := declaration path text d
        if ok : d.header.words = ["codes",family,"c",symbol] ∧
            requested raw.header.words = some (family,symbol) then
          match valid : Codes.checkHeader raw.header family ["c",symbol] with
          | .error e => throw e
          | .ok () => return ⟨text,m,d,family,env,doc,loaded,List.mem_of_find?_eq_some has,ok.1,ok.2,header_iff.mp valid,linked⟩
        throw s!"macro '{symbol}' has no original declaration at {d.header.location}"

/-- Values in the actual column order in the original declaration.
    Sparse assignments and the declaration order come from the code index. -/
structure Expected (codes : Codes) (d : Declaration) where
  group : CodeGroup
  layout : Layout
  rows : List Row
  names : Group group (tokens d)
  shape : layout? d = some layout
  values : Rows codes d layout 0 group.members.toList rows

def expected? (codes : Codes) (d : Declaration) : Except String (Expected codes d) := do
  match read : CodeGroup.read d.header (vocabulary d).body with
  | .error e => throw e
  | .ok g =>
    match shape : layout? d with
    | none => throw "invalid code column schema"
    | some fields =>
      match value : rows? codes d fields 0 g.members.toList with
      | none => throw "invalid code family row"
      | some rs => return ⟨g,fields,rs,read_sound read,shape,rows_iff.mp value⟩

theorem Expected.order (e : Expected cs d) : Numbered (tokens d) (e.rows.map Row.entry) := by
  rw [e.values.entries]
  exact e.names.numbered

theorem Expected.member_iff (e : Expected cs d) :
    (name,tag_) ∈ e.rows.map Row.entry ↔ Has (tokens d) name tag_ := by
  constructor
  · exact fun h => ⟨_,e.order,h⟩
  · rintro ⟨_,parsed,mem⟩
    rw [e.order.unique parsed]
    exact mem

end ViveProofs.Codes.CHeader
