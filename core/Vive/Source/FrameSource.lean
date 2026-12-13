-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameInterface
import Vive.Source.LocalNames
import Vive.Source.Bodies.Dispatch

namespace Vive.Source

abbrev Issuers := Std.HashMap String (String × Nat)

/-- A type and a code family can have the same name and different issuers. -/
structure Issued where
  nominal : Issuers := {}
  codes : Issuers := {}
  tables : Issuers := {}
  deriving Inhabited

/-- Names and expansion sites available while reading file headers. -/
structure HeaderBindings where
  types : Surface.Frame.TypeNames := {}
  inputs? : Option InputTemplates := none
  sites : Array Surface.Frame.RowOrigin := #[]
  issued : Issued := {}
  providers : String → Surface.Frame.TypeNames := fun _ => {}
  typeName? : Option Surface.TypeLookup := none
  deriving Inhabited

instance : Coe Surface.Frame.TypeNames HeaderBindings := ⟨fun types => {types}⟩

/-- A generated header can refer forward to a type in its own instance. -/
def HeaderBindings.expanded (b : HeaderBindings) (e : Surface.Frame.Expansion) :=
  let resolve := Surface.Frame.Dimension.lookup b.types fun site name => do
    let some owner := (e.site? site.sourceLine).bind (·.owner? site.sourceColumn) | return name
    if let some i := owner.instance? then
      if let some key := b.types.lookup? name then
        if b.issued.nominal[name]? == some (owner.file,i) then return key
    (b.providers owner.file).literal? b.types name
  {b with sites := e.sites, typeName? := some resolve}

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
