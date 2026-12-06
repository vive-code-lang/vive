-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lookup.Producer
import ViveProofs.Codes.Lookup.Producer.Installed

/-! A source-to-graph certificate for the production spelling lookup.
    It matches the four generated private declarations to the retained
    catalog and their selected instructions, then derives the lookup
    contract by the producer theorem. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
namespace Lookup
open Codes.Lookup (Origin Kernel Valid Certificate)
open Codes.Lookup.Producer (generated)
open Codes.Lookup.Producer.Render (Catalogued Limits catalogue)
open Vive.Compiler.Correspondence (fileTables)
open Vive.Core (Result)
open Vive.Surface.Frame (DeclarationFamily declarationFamilies)
open Codes.Lookup.Producer

structure Readback (t : ViveProofs.Surface.Translation files root) (o : Origin files q) (kernel : Kernel t.selected.graph q) where
  request : Request
  prepared : Prepared (Source.codeParts o.doc.header.words).1 request
  search : DeclarationFamily
  library : Library search
  labels : Array Key
  loaded : keys o.doc o.field = .ok labels
  declaration : Vive.Source.Declaration
  header : Vive.Surface.Frame.CodeColumns.header o.group o.doc id = .ok declaration
  name : CoreSyntax.Header.Name (groupName o.doc)
  limits : Limits labels
  tables : Catalogued (fileTables files t.input) t.selected.named kernel.toLayout (groupName o.doc) labels q.decl.origin (o.index+1)

private def witness (r : Result α) : Result {x // r = .ok x} :=
  match r with | .error e => .error e | .ok x => .ok ⟨x,rfl⟩

private def library : Result {d // Library d} := do
  let ⟨fs,read⟩ ← witness (declarationFamilies "std/code_lookup.vive" Vive.Surface.Frame.CodeLookup.source)
  match found : fs["CodeLookup"]? with
  | some d => return ⟨d,(Collection.lookup_iff read).mp found⟩
  | none => throw "missing standard CodeLookup family"

def readback (t : ViveProofs.Surface.Translation files root) (o : Origin files q) (kernel : Kernel t.selected.graph q) :
    Result (Readback t o kernel) := do
  let ⟨r,read⟩ ← witness (request q.decl.origin (o.index+1) (Source.codeParts o.doc.header.words).1)
  let ⟨labels,loaded⟩ ← witness (keys o.doc o.field)
  let ⟨decl,h⟩ ← witness (Vive.Surface.Frame.CodeColumns.header o.group o.doc id)
  let ⟨family,lib⟩ ← library
  let group := groupName o.doc
  if n : Vive.Identifier.valid group true then
    if c : Limits labels then
      let cols ← catalogue (fileTables files t.input) t.selected.named kernel.toLayout group labels q.decl.origin (o.index+1)
      return ⟨r,request_iff.mp read,family,lib,labels,loaded,decl,h,(Grammar.Lexical.name_iff _ _).mp n,c,cols⟩
    throw s!"lookup '{o.name}' exceeds the literal table capacity"
  throw s!"invalid lookup table name '{group}'"

section

variable {files : Vive.Source.Files} {root : String} {q : Vive.Core.CheckedProc}
  {t : ViveProofs.Surface.Translation files root} {o : Origin files q} {kernel : Kernel t.selected.graph q}

theorem Readback.plan (r : Readback t o kernel) : Plan o.doc o.field r.labels.toList :=
  (keys_iff (original_present o)).mp r.loaded

theorem Readback.image (r : Readback t o kernel) : kernel.image = generated r.labels :=
  r.tables.image r.name r.plan.nonempty (by simpa using r.plan.admissible) r.limits

theorem Readback.aligned (r : Readback t o kernel) : Aligned o.doc o.field o.group.members.toList r.labels.toList := by
  obtain ⟨es,m,l⟩ := r.plan
  have number := o.indexed.numbered
  rw [m.unique number] at l
  exact l.aligned number (original_present o) (numbering_of_header l r.header)

theorem Readback.valid (r : Readback t o kernel) : Valid kernel.image o.group o.keys := by
  rw [r.image]
  apply r.aligned.valid_iff.mpr
  simpa using r.plan.serves (by simpa using r.limits.capacity)

def Readback.column (r : Readback t o kernel) (f : Render.Field) : Render.Column := Render.column (groupName o.doc) f r.labels

theorem Readback.sound (r : Readback t o kernel) (f : Render.Field) : Render.Sound (r.column f) :=
  Render.sound r.name (by simpa using r.plan.admissible) r.plan.nonempty r.limits f

def Readback.output (r : Readback t o kernel) : List String := emitted o.doc r.request r.labels.toList r.search

theorem Readback.expansion (r : Readback t o kernel) :
    expand q.decl.origin (o.text.splitOn "\n").toArray o.index = .ok r.output.toArray := by
  apply (source_iff (header_live o)).mpr
  have field := (r.prepared.selector o.header).2
  exact ⟨r.request,r.labels.toList,r.search,r.prepared,field.symm ▸ r.plan,r.library,rfl⟩

theorem Readback.prefix (r : Readback t o kernel) :
    r.output.take 12 = Render.renderedRows (Render.columns (groupName o.doc) r.labels) := by
  have len := Render.emitted_size r.labels (groupName o.doc)
  unfold output emitted
  simp only [Array.toArray_toList,List.append_assoc]
  rw [←Render.emitted,←len,←Array.length_toList,List.take_left]

theorem Readback.retained (r : Readback t o kernel) (f : Render.Field) :
    ∃ ms m d, files.modules = .ok ms ∧ m ∈ ms ∧ d ∈ m.declarations.toList ∧
      Render.Site d q.decl.origin (o.index+1) ∧ Render.Source (r.column f) d ∧
      (Render.target kernel.toLayout f).cert.table = (r.column f).table := by
  let chosen := r.tables.columns f
  obtain ⟨ms,m,_,_,ok,unit,mem,_⟩ := chosen.entry.source.source
  exact ⟨ms,m,_,ok,unit,mem,chosen.site,chosen.source,chosen.table (r.sound f)⟩

end

structure Generated (files : Vive.Source.Files) (root : String) extends Certificate files root where
  recovered : Readback toCertificate.toTranslation toCertificate.source toCertificate.kernel

/-- Check the retained lexical rows and selected workers against the
    producer. Their agreement gives the all-input hit and miss contract. -/
def certify (files : Vive.Source.Files) (root : String) : Result (Generated files root) := do
  let t ← ViveProofs.Surface.certify files root
  match found : t.selected.graph.findProc? root with
  | none => throw s!"missing lookup entry '{root}'"
  | some q =>
    let some o := Codes.Lookup.origin? files q | throw s!"missing code family at {q.decl.location}"
    let some k := Codes.Lookup.kernel? t.selected.graph q | throw s!"unsupported code lookup body '{root}'"
    let r ← readback t o k
    return ⟨⟨t,q,found,o,k,r.valid⟩,r⟩

theorem Generated.hit_iff (c : Generated files root) (a : Codes.Lookup.Input) (v : UInt64) :
    Codes.Lookup.Returns c.selected.graph c.proc a (some v) ↔ (a.data.toArray,v.toNat) ∈ c.recovered.labels.toList := by
  rw [c.kernel.returns_iff,c.recovered.image]
  exact keys_query_iff (original_present c.source) c.recovered.loaded c.recovered.limits.capacity

end Lookup

end ViveProofs.Parser.Family
