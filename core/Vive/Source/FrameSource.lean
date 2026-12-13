-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameInterface
import Vive.Source.Bodies.Dispatch

namespace Vive.Source

/-- Names and expansion sites available while reading file headers. -/
structure HeaderBindings where
  types : Surface.Frame.TypeNames := {}
  inputs? : Option InputTemplates := none
  sites : Array Surface.Frame.RowOrigin := #[]
  providers : String → Surface.Frame.TypeNames := fun _ => {}
  deriving Inhabited

instance : Coe Surface.Frame.TypeNames HeaderBindings := ⟨fun types => {types}⟩

def HeaderBindings.expanded (b : HeaderBindings) (e : Surface.Frame.Expansion) :=
  {b with sites := e.sites}

/-- Resolve literals and supplied names in the same lexical environment
    used when reading the corresponding procedure body. -/
def HeaderBindings.typeName? (b : HeaderBindings) : Option (Surface.Site → String → String) :=
  if b.sites.isEmpty then none else some fun site name =>
    let provider := b.sites[site.line-1]?.bind (·.module? site.sourceColumn)
    provider.elim name fun file => (b.providers file).resolve name

/-- The logical declarations and their bodies share an expansion and line
    numbering. Keep their parsed headers until the bodies have been lowered. -/
structure FrameSource where
  expansion : Option Surface.Frame.Expansion := none
  headers : Bodies.Headers := {}
  inferred : List Nat := []
  interfaces : Bodies.Interfaces := {}
  scope : FrameInterface := {}
  privateTables : Surface.Frame.Tables := {}
  privateCases : Surface.Frame.Codes := {}
  deriving Inhabited

/-- The defining file sees complete layouts before lowering any body.
    Its published interface still carries only the fields a client may use. -/
def FrameSource.localScope (s : FrameSource) : FrameInterface :=
  let shapes := s.interfaces.fold (fun shapes _ (_,_,ds) =>
    ds.foldl (fun layouts d =>
      let (hidden,_,words) := recordModifiers d.header.words
      if hidden || words.head? == some "resource" then layouts.declare d else layouts) shapes) s.scope.shapes
  let codes := if s.privateCases.direct.isEmpty && s.privateCases.staticTables.isEmpty then s.scope.codes
    else s.privateCases.includeDirect s.scope.codes
  {s.scope with shapes,codes}

end Vive.Source
