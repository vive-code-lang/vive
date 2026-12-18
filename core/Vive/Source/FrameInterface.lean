-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Family.Declarations
import Vive.Surface.Frame.Logical.Header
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
    let vars := match row.signature? with
      | some (.inputs _ vars) => vars
      | _ => #[]
    let vars := vars.map fun t => {t with toSite := name.toSite}
    return {tokens := vars ++ Surface.Frame.Logical.captured slot}

/-- The lexical interface needed to elaborate a logical procedure. Types and
    call modes come from the same captured sources, including package replay. -/
structure FrameInterface where
  inputs? : Option InputTemplates := none
  calls : Surface.Frame.Callables := {}
  shapes : Surface.Frame.RecordShapes := {}
  tables : Surface.Frame.Tables := {}
  codes : Surface.Frame.Codes := {}
  templates : Surface.Frame.TemplateScope := {}
  deriving Inhabited

/-- Scope template literals to the declarations that supplied them. -/
def FrameInterface.forBody (env : FrameInterface) (sites : Array Surface.Frame.RowOrigin) : FrameInterface :=
  let calls := if sites.isEmpty then env.calls else {env.calls with bodySites := sites}
  let codes := if calls.definitions.isEmpty then env.codes else
    {env.codes with definition? := calls.scopeAt?,owner? := calls.owner?}
  {env with calls,codes}

/-- A published input group and a declaration family can share a name. -/
def templateName? (key : String) (d : Surface.Frame.DeclarationFamily) : Option String := do
  let name ← if d.signature?.isSome then
      (key.dropPrefix? (Surface.Frame.Logical.publicKey "")).map Substring.toString
    else some key
  guard (Identifier.validPath (SourceSlots.spelling name) true)
  return name

def FrameInterface.inputTemplates (env : FrameInterface) : Surface.Frame.TemplateScope :=
  env.inputs?.elim {} fun groups => groups.imports.extend (groups.own.filter fun _ row => row.exported)

def FrameInterface.ownInputs (env : FrameInterface) : Surface.Frame.DeclarationFamilies :=
  env.inputs?.elim {} (·.own)

/-- Restore the name, its visibility bounds and any worker keyword to their source positions. -/
def ScopedPlace.locate (e : Surface.Frame.Expansion) (p : ScopedPlace) : ScopedPlace :=
  let point := fun (x : Nat × Nat) => (e.site? x.1).elim x (·.tokenSite x.2)
  {p with site := point p.site, start := point p.start, stop := point p.stop,
          call? := p.call?.map fun w => {w with
            keyword := point w.keyword
            body? := w.body?.map fun b => {b with through := p.stop.1}}}

/-- Map locations in expanded source back to the originating file or template. -/
def locateDeclaration (expanded : Surface.Frame.Expansion) (d : Declaration) : Declaration :=
  let locate := expanded.locate
  let template := (expanded.site? d.header.number).bind (·.file)
  {d with header := locate d.header, body := d.body.map locate,
          scopedPlaces? := d.scopedPlaces?.map (·.map (ScopedPlace.locate expanded)),
          localHeader? := if template.isNone || template == expanded.localFamilyFile then d.localHeader? else none}

end Vive.Source
