-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Attach
import ViveProofs.Parser.Family.Lookup.Producer
import ViveProofs.Codes.Lookup
import ViveProofs.Codes.Lookup.Producer.Installed

/-! A source-to-graph certificate for the production spelling lookup.
    It checks the selected comparison chain or the indexed
    declarations and derives the lookup contract by the producer
    theorem. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
namespace Lookup
open Codes.Lookup (Origin Kernel Worker Valid Certificate)
open Codes.Lookup.Producer (generated)
open Codes.Lookup.Producer.Render (Catalogued Limits catalogue)
open Vive.Compiler.Correspondence (fileTables)
open Vive.Core (Result)
open Vive.Surface.Frame (DeclarationFamily declarationFamilies)
open Codes.Lookup.Producer

abbrev Tables (t : ViveProofs.Surface.Translation files root) (o : Origin files q) (labels : Array Key)
    (kernel : Kernel t.selected.graph q) :=
  Catalogued (fileTables files t.input) t.selected.named kernel.toLayout (groupName o.doc) labels q.decl.origin (o.index+1)

inductive Installed (t : ViveProofs.Surface.Translation files root) (o : Origin files q) (labels : Array Key) :
    Worker t.selected.graph q → Type where
  | indexed (selected : strategy labels = .indexed) (tables : Tables t o labels k) : Installed t o labels (.indexed k)
  | literals (selected : strategy labels = .literals) : Installed t o labels (.literals labels k)
  | single (selected : strategy labels = .single b) : Installed t o labels (.single labels b k)

attribute [local irreducible] Vive.Surface.Frame.CodeLookup.keys in
structure Readback (t : ViveProofs.Surface.Translation files root) (o : Origin files q) (kernel : Worker t.selected.graph q) where
  request : Request
  prepared : Prepared (Source.codeParts o.doc.header.words).1 request
  search : DeclarationFamily
  labels : Array Key
  library : Library labels search
  loaded : keys o.doc o.field = .ok labels
  declaration : Vive.Source.Declaration
  header : Vive.Surface.Frame.CodeColumns.header o.group o.doc id = .ok declaration
  name : CoreSyntax.Header.Name (groupName o.doc)
  limits : Limits labels
  installed : Installed t o labels kernel

private def library (labels : Array Key) : Result {d // Library labels d} := do
  let ⟨fs,read⟩ ← Result.attach (declarationFamilies "std/code_lookup.vive" Vive.Surface.Frame.CodeLookup.source)
  match found : fs[(strategy labels).family]? with
  | some d => return ⟨d,(Collection.lookup_iff read).mp found⟩
  | none => throw s!"missing standard {(strategy labels).family} family"

private def installed (t : ViveProofs.Surface.Translation files root) (o : Origin files q) (labels : Array Key) :
    Result ((k : Worker t.selected.graph q) × Installed t o labels k) := do
  match h : strategy labels with
  | .literals =>
    let some k := Codes.Lookup.Literals.form? q labels | throw s!"unsupported literal lookup body '{root}'"
    return ⟨.literals labels k,.literals h⟩
  | .single b =>
    let some k := Codes.Lookup.Single.form? t.selected.graph q labels b | throw s!"unsupported single-candidate body '{root}'"
    return ⟨.single labels b k,.single h⟩
  | .indexed =>
    let some k := Codes.Lookup.kernel? t.selected.graph q | throw s!"unsupported indexed lookup body '{root}'"
    let tables ← catalogue (fileTables files t.input) t.selected.named k.toLayout (groupName o.doc) labels q.decl.origin (o.index+1)
    return ⟨.indexed k,.indexed h tables⟩

def readback (t : ViveProofs.Surface.Translation files root) (o : Origin files q) :
    Result ((k : Worker t.selected.graph q) × Readback t o k) := do
  let ⟨r,read⟩ ← Result.attach (request q.decl.origin (o.index+1) (Source.codeParts o.doc.header.words).1)
  let ⟨labels,loaded⟩ ← Result.attach (keys o.doc o.field)
  let ⟨decl,h⟩ ← Result.attach (Vive.Surface.Frame.CodeColumns.header o.group o.doc id)
  let ⟨family,lib⟩ ← library labels
  let group := groupName o.doc
  if n : Vive.Identifier.valid group true then
    if c : Limits labels then
      let ⟨k,worker⟩ ← installed t o labels
      return ⟨k,r,request_iff.mp read,family,labels,lib,loaded,decl,h,(Grammar.Lexical.name_iff _ _).mp n,c,worker⟩
    throw s!"lookup '{o.name}' exceeds the literal table capacity"
  throw s!"invalid lookup table name '{group}'"

section

variable {files : Vive.Source.Files} {root : String} {q : Vive.Core.CheckedProc}
  {t : ViveProofs.Surface.Translation files root} {o : Origin files q} {kernel : Worker t.selected.graph q}
  {indexed : Kernel t.selected.graph q}

theorem Readback.plan (r : Readback t o kernel) : Plan o.doc o.field r.labels.toList :=
  (keys_iff (original_present o)).mp r.loaded

private theorem Installed.image (selected : Installed t o labels kernel)
    (name : CoreSyntax.Header.Name (groupName o.doc)) (plan : Plan o.doc o.field labels.toList)
    (limits : Limits labels) : kernel.image = generated labels := by
  cases selected with
  | indexed _ tables => exact tables.image name plan.nonempty (by simpa using plan.admissible) limits
  | literals | single => rfl

theorem Readback.image (r : Readback t o kernel) : kernel.image = generated r.labels :=
  r.installed.image r.name r.plan r.limits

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
  exact ⟨r.request,r.labels.toList,r.search,r.prepared,field.symm ▸ r.plan,(by simpa using r.library),rfl⟩

/-- Only functions and code declarations receive the visibility prefix. -/
private theorem unchanged (h : line.toList.head? ≠ some 'f' ∧ line.toList.head? ≠ some 'c') :
    publish exported line = line := by
  have noFn : ¬line.startsWith "fn " := by
    intro starts
    obtain ⟨_,eq⟩ := (Text.startsWith_iff ..).mp starts
    exact h.1 (by rw [eq]; rfl)
  have noCodes : ¬line.startsWith "codes " := by
    intro starts
    obtain ⟨_,eq⟩ := (Text.startsWith_iff ..).mp starts
    exact h.2 (by rw [eq]; rfl)
  simp [publish,noFn,noCodes]

private theorem kept (cs : List Render.Column) :
    (Render.renderedRows cs).map (publish exported) = Render.renderedRows cs := by
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro line member
  obtain ⟨col,_,hit⟩ := List.mem_flatMap.mp member
  apply unchanged
  simp only [Render.Column.lines,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · simp [Render.Column.header]
    decide
  · simp [Render.text]

theorem Readback.prefix (r : Readback t o (.indexed indexed)) :
    r.output.take 8 = Render.renderedRows (Render.columns (groupName o.doc) r.labels) := by
  have selected : strategy r.labels = .indexed := match r.installed with | .indexed h _ => h
  have len := Render.emitted_size r.labels (groupName o.doc)
  unfold output emitted rendered
  simp only [Array.toArray_toList,selected,Bool.false_eq_true,↓reduceIte,List.append_assoc]
  rw [←len,←Array.length_toList,←List.map_take,List.take_left,Render.emitted,kept]

def Readback.tables (r : Readback t o (.indexed indexed)) : Tables t o r.labels indexed :=
  match r.installed with | .indexed _ tables => tables

theorem Readback.retained (r : Readback t o (.indexed indexed)) (f : Render.Field) :
    ∃ ms m d, files.modules = .ok ms ∧ m ∈ ms ∧ d ∈ m.declarations.toList ∧
      Render.Site d q.decl.origin (o.index+1) ∧ Render.Source (r.column f) d ∧
      (Render.target indexed.toLayout f).cert.table = (r.column f).table := by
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
    let ⟨k,r⟩ ← readback t o
    return ⟨⟨t,q,found,o,k,r.valid⟩,r⟩

theorem Generated.hit_iff (c : Generated files root) (a : Codes.Lookup.Input) (v : UInt64) :
    Codes.Lookup.Returns c.selected.graph c.proc a (some v) ↔ (a.data.toArray,v.toNat) ∈ c.recovered.labels.toList := by
  rw [c.kernel.returns_iff,c.recovered.image]
  exact keys_query_iff (original_present c.source) c.recovered.loaded c.recovered.limits.capacity

end Lookup

end ViveProofs.Parser.Family
