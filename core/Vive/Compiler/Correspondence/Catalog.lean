-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.FrameReader
import Vive.Compiler.Correspondence.Framed.Flow
import Vive.Compiler.Correspondence.Selection.Instances
import Vive.Compiler.Correspondence.Tables.Source

/-! The catalog distinguishes retained Surface bodies from supplied Core
    definitions. Each declaration shares its source lookup across roots. -/
namespace Vive.Compiler.Correspondence
open Core

structure Layouts where
  schemas : Frame.Schemas
  literals : Std.HashMap String Source.Declaration
  bindings : Std.HashMap (String × String) Source.Signature
  children : Thunk (Result Slices.Index) := Thunk.pure (.ok {})
  inherited : Std.HashSet String := {}
  fields : List ByteFields
  types : Option (Thunk (Result TypeScope))
  providers : Thunk (Result (Std.HashMap String Proc))

abbrev Sources := String → Result Frame.Source

/-- Keep the two source interpretations independent. Each delayed read
    is equal to the corresponding interpretation at this file. -/
structure Reads (s : Frame.Source) (origin : String) where
  observed : {t : Thunk (Result Surface.Frame.ObservedBody) // t.get = Frame.readBody s origin} :=
    ⟨deferredIndex fun _ => Frame.readBody s origin,rfl⟩
  framed : {t : Thunk (Result Framed.Program) // t.get = Framed.readProgram s origin} :=
    ⟨deferredIndex fun _ => Framed.readProgram s origin,rfl⟩

/-- The readings of one physical lexical frame and all its helpers. -/
structure FrameReaders (s : Frame.Source) (origin : String) where
  surface : {t : Thunk (Result Surface.Frame.State) // t.get = s.elaborate origin} :=
    ⟨deferredIndex fun _ => s.elaborate origin,rfl⟩
  independent : {t : Thunk (Result (List Framed.Flow × Framed.Family)) // t.get = Framed.readFamily s origin} :=
    ⟨deferredIndex fun _ => Framed.readFamily s origin,rfl⟩

def FrameReaders.select (s : Frame.Source) (f : FrameReaders (Framed.enclosing s) origin) : Reads s origin where
  observed := ⟨deferredIndex fun _ => Frame.observedBody s f.surface.val,by
    change Frame.observedBody s f.surface.val = Frame.readBody s origin
    unfold Frame.readBody Frame.observedBody
    rw [f.surface.property]
    rfl⟩
  framed := ⟨deferredIndex fun _ => Framed.selectProgram s f.independent.val.get,by
    change Framed.selectProgram s f.independent.val.get = Framed.readProgram s origin
    rw [f.independent.property]
    rfl⟩

structure Recorded where
  source : Frame.Source
  origin : String
  reads : Reads (source.specialize []) origin := {}

/-- Type arguments affect translated calls and instructions. They affect
    the lexical reading itself only for projected child windows. -/
def Recorded.specialize (r : Recorded) (types : List Ty) : Reads (r.source.specialize types) r.origin :=
  match types with
  | [] => r.reads
  | _ :: _ =>
    match plain : r.source.slice? with
    | none =>
      ⟨r.reads.observed,⟨r.reads.framed.val,r.reads.framed.property.trans (Framed.readProgram_specialize plain _)⟩⟩
    | some _ => {observed := r.reads.observed}

abbrev Catalog.Entry := Thunk (Result (Option Recorded))

/-- `none` denotes a supplied Core definition or archive boundary.
    An error interpreting a retained definition never becomes a Core body. -/
structure Catalog where
  bodies : Std.HashMap String Catalog.Entry
  tables : Tables.Pool := {}
  /-- Lexical type names, frame layouts and progress promises at the worker’s site. -/
  scope : String → String → Result (Source.FrameInterface × Layouts)
  /-- The linked header and its modifiers select a shared interface. -/
  implementation : Proc → List String → Option Source.Signature
  /-- An archive can carry lowered declarations without the defining lexical scope. -/
  captured : Proc → Bool

/-- Classify a declaration the first time a root reaches it. -/
def Catalog.ofProgram (p : Checked) (read : CheckedProc → Result (Option Recorded)) (tables : Tables.Pool := {})
    (scope : String → String → Result (Source.FrameInterface × Layouts) := fun _ _ => .error "missing lexical scope")
    (implementation : Proc → List String → Option Source.Signature := fun _ _ => none)
    (captured : Proc → Bool := fun _ => true) : Catalog :=
  ⟨p.procs.foldl (fun m q => m.insert q.decl.name (deferredIndex fun _ => read q)) {},tables,scope,implementation,captured⟩

def Catalog.load (catalog : Catalog) (name : String) : Result (Option Recorded) :=
  match catalog.bodies[name]? with
  | some body => body.get
  | none => .error s!"missing source classification for '{name}'"

def Catalog.lookup (catalog : Catalog) (name : String) : Result (Option Frame.Source) :=
  (catalog.load name).map (Option.map Recorded.source)

instance : CoeFun Catalog (fun _ => String → Result (Option Frame.Source)) := ⟨Catalog.lookup⟩

def Catalog.missingBody := "no retained, unambiguous Surface definition for this procedure"

def Catalog.retained (catalog : Catalog) : Sources := fun name => do
  (← catalog name).elim (.error Catalog.missingBody) pure

end Vive.Compiler.Correspondence
