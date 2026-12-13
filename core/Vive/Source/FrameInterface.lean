-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def InputTemplates.lookup (s : InputTemplates) : Surface.Frame.InputLookup := fun name =>
  if name.startsWith ".." then ((s.own[name]?).bind (·.inputs?)).map Except.ok else
  let key := Surface.Frame.Logical.publicKey name
  match s.imports.lookup? key with
  | some row => some <| row.inputs?.elim (.error s!"unresolved signature '{name}' from '{row.file}'") .ok
  | none =>
    match s.imports.published.providers key with
    | a :: b :: _ => some (.error s!"ambiguous signature '{name}' from '{a.file}' and '{b.file}'")
    | _ => none

def InputTemplates.reader (s : InputTemplates) : Surface.Frame.InputScope := {inherited? := some s.lookup}

/-- The lexical interface needed to elaborate a logical procedure. Types and
    call modes come from the same captured sources, including package replay. -/
structure FrameInterface where
  inputs? : Option InputTemplates := none
  calls : Surface.Frame.Callables := {}
  shapes : Surface.Frame.RecordShapes := {}
  tables : Surface.Frame.Tables := {}
  codes : Surface.Frame.Codes := {}
  families : Surface.Frame.DeclarationFamilies := {}
  published : Surface.Frame.PublishedTemplates := {}
  deriving Inhabited

def FrameInterface.templates (env : FrameInterface) : Surface.Frame.TemplateScope :=
  ⟨env.families,env.published⟩

/-- A published input group and a declaration family can share a name. -/
def templateName? (key : String) (d : Surface.Frame.DeclarationFamily) : Option String := do
  let name ← if d.inputs?.isSome then
      (key.dropPrefix? (Surface.Frame.Logical.publicKey "")).map Substring.toString
    else some key
  guard ((name.splitOn ".").all Surface.validName)
  return name

def FrameInterface.inputTemplates (env : FrameInterface) : Surface.Frame.TemplateScope :=
  env.inputs?.elim {} fun groups => groups.imports.extend groups.own

def FrameInterface.ownInputs (env : FrameInterface) : Surface.Frame.DeclarationFamilies :=
  env.inputs?.elim {} (·.own)

def FrameInterface.importFields (env provider : FrameInterface) : FrameInterface :=
  {inputs? := env.inputs?, calls := env.calls,
   codes := env.codes.includeDirect provider.codes,
   shapes := env.shapes.includeDirect provider.shapes,
   tables := provider.tables.fold (fun m n rows => m.insert n rows) env.tables,
   families := env.families.union provider.families,
   published := env.published}

def FrameInterface.includeProvider (env provider : FrameInterface) : FrameInterface :=
  let calls := env.calls.withLocals provider.calls
  let env := env.importFields provider
  let shapes := env.shapes.withChildNames (calls.childNames provider.calls)
  {env with calls, shapes := calls.aliasShapes shapes}

/-- Map locations in expanded source back to the originating file or template. -/
def locateDeclaration (expanded : Surface.Frame.Expansion) (d : Declaration) : Declaration :=
  let locate := expanded.locate
  let template := (expanded.site? d.header.number).bind (·.file)
  {d with header := locate d.header, body := d.body.map locate,
          localHeader? := if template.isNone || template == expanded.localFamilyFile then d.localHeader? else none}

end Vive.Source
