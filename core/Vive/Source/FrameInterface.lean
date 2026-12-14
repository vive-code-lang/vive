-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Family.Declarations
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Origins
import Vive.Surface.Frame.Tables

namespace Vive.Source

/-- Public declarations in this file and the scope for names imported here.
    Keep them separate so local declarations take effect in source order. -/
structure InputTemplates where
  own : Surface.Frame.DeclarationFamilies := {}
  imports : Surface.Frame.TemplateScope := {}

def InputTemplates.before (s : InputTemplates) (origin : String × Nat) (name : String) :
    Option Surface.Frame.DeclarationFamily := do
  let entries ← s.imports.definitions[origin.1]?
  let row ← entries[Surface.Frame.Logical.publicKey name]?
  guard (row.file != origin.1 || row.firstLine < origin.2)
  return row

def InputTemplates.declaration? (s : InputTemplates) : Surface.Frame.InputKey → Option Surface.Frame.DeclarationFamily
  | (some id,name) => s.before id name
  | (none,name) => if name.startsWith ".." then s.own[name]? else s.imports.lookup? (Surface.Frame.Logical.publicKey name)

def InputTemplates.lookup (s : InputTemplates) : Surface.Frame.InputLookup := fun (origin,name) => do
  let row ← s.declaration? (origin,name)
  return row.inputs?.elim (.error s!"unresolved signature '{name}' from '{row.file}'") .ok

def InputTemplates.reader (s : InputTemplates) : Surface.Frame.InputScope := {inherited? := some s.lookup}

def InputTemplates.signature? (s : InputTemplates) (origin? : Option (String × Nat)) (name : Surface.Token) :
    Option Surface.Frame.Logical.SignatureTemplate := do
  let row ← s.declaration? (origin?,name.text)
  match row.signature? with
  | some (.whole sig) => return {sig with tokens := sig.tokens.map fun t => {t with toSite := name.toSite}}
  | _ =>
    let slot := origin?.elim name fun origin => {name with role := .issuedInput origin}
    return {tokens := Surface.Frame.Logical.captured slot}

/-- The lexical interface needed to elaborate a logical procedure. Types and
    call modes come from the same captured sources, including package replay. -/
structure FrameInterface where
  inputs? : Option InputTemplates := none
  calls : Surface.Frame.Callables := {}
  frames : Std.HashMap String FrameSyntax.Frame := {}
  shapes : Surface.Frame.RecordShapes := {}
  tables : Surface.Frame.Tables := {}
  codes : Surface.Frame.Codes := {}
  templates : Surface.Frame.TemplateScope := {}
  deriving Inhabited

def FrameInterface.frame? (env : FrameInterface) (marker : String) : Option FrameSyntax.Frame :=
  let label := marker.drop 1
  let find := fun n => env.frames[env.calls.nominals.getD n n]?
  find label <|> (Identifier.qualified label).bind (find ·.1)

/-- Bodies see the defining file’s places or the words it exposed.
    Core still checks each state and the identity of every physical slot. -/
def FrameInterface.framePlaces (env : FrameInterface) (origin marker : String) : List Formal := Id.run do
  let some f := env.frame? marker | return []
  let fields := if f.origin == origin then f.fields else f.fields.filter fun x => f.exposed.contains x.name
  return fields.map fun x => {name := x.name, type := x.type, live := false}

/-- A published input group and a declaration family can share a name. -/
def templateName? (key : String) (d : Surface.Frame.DeclarationFamily) : Option String := do
  let name ← if d.signature?.isSome then
      (key.dropPrefix? (Surface.Frame.Logical.publicKey "")).map Substring.toString
    else some key
  guard (((SourceSlots.spelling name).splitOn ".").all (Identifier.valid · true))
  return name

def FrameInterface.inputTemplates (env : FrameInterface) : Surface.Frame.TemplateScope :=
  env.inputs?.elim {} fun groups => groups.imports.extend (groups.own.filter fun _ row => row.exported)

def FrameInterface.ownInputs (env : FrameInterface) : Surface.Frame.DeclarationFamilies :=
  env.inputs?.elim {} (·.own)

/-- A renamed place has a declaration and two visibility boundaries.
    All three positions refer to the expanded token stream. -/
def ScopedPlace.locate (e : Surface.Frame.Expansion) (p : ScopedPlace) : ScopedPlace :=
  let point := fun (x : Nat × Nat) => (e.site? x.1).elim x (·.tokenSite x.2)
  {p with site := point p.site, start := point p.start, stop := point p.stop}

/-- Map locations in expanded source back to the originating file or template. -/
def locateDeclaration (expanded : Surface.Frame.Expansion) (d : Declaration) : Declaration :=
  let locate := expanded.locate
  let template := (expanded.site? d.header.number).bind (·.file)
  {d with header := locate d.header, body := d.body.map locate,
          scopedPlaces? := d.scopedPlaces?.map (·.map (ScopedPlace.locate expanded)),
          localHeader? := if template.isNone || template == expanded.localFamilyFile then d.localHeader? else none}

end Vive.Source
