-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Files
import Vive.Compiler.Correspondence.Sources.Physical
import ViveProofs.Parser.Layout.Retained.Dispatch

/-! Logical sources returned by the whole-program file catalog are
    tied to a checked worker at its defining file. The retained text
    supplies the declaration and the scoped body. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core.Result (bind_ok)
open Vive.Surface.Package (FramedText)

/-- Use the selected source's own family environment and lexical
    resolver, including when the worker has a window projection. -/
abbrev FromText (snapshot : FramedText) (file proc : String) (s : Frame.Source) :=
  Captured snapshot file proc s.environment s.resolve s

theorem Captured.atWorker (h : Captured snapshot file proc env resolve worker) (same : bare worker = bare s) :
    s.environment = env ∧ FromText snapshot file proc s := by
  obtain ⟨line,header,parent,key,origin,route⟩ := h
  rw [same] at route
  have names : s.resolve = resolve := (congrArg (·.resolve) route.context).trans origin.names
  have environment : s.environment = env := (congrArg (·.environment) route.context).trans origin.environment
  refine ⟨environment,?_⟩
  unfold FromText
  rw [names,environment]
  exact ⟨line,header,parent,key,origin,route⟩

/-- The selected worker has the same fields and tables as forward lowering,
    independently of which declarations precede its header. -/
theorem file_layouts {imports : Vive.Source.FrameInterface} {p : Vive.Source.FrameSource}
    (h : LogicalSource.find (LogicalSource.prepare schemas (p.localScope imports) file snap)
      target resolve = .ok (some worker)) :
    let forward := Vive.Source.bodyContext (some file) imports p
    worker.source.environment.shapes = forward.shapes ∧ worker.source.environment.tables = forward.tables := by
  obtain ⟨_,_,_,_,at_,route⟩ := lookup h
  have env := (congrArg (·.environment) route.context).trans at_.environment
  exact ⟨congrArg (·.shapes) env,congrArg (·.tables) env⟩

/-- Use the captured frame, or prepare the unbound text just as admission does. -/
def preparation (files : Vive.Source.Files) (file : String) : Vive.Source.FrameSource :=
  (files.preparedFrames[file]? <|> do
    guard (!files.names.contains file)
    let text ← files.texts.lookup file
    (Vive.Source.standaloneFrame text (some file) (files.frameImports.getD file {})).toOption).getD {}

def snapshot (files : Vive.Source.Files) (file text : String) : FramedText :=
  .ofFile text (preparation files file) (files.names.getD file {})

theorem payload (h : LogicalSource.find (LogicalSource.prepare schemas env file snap) target resolve = .ok (some worker))
    (same : bare worker.source = bare s) : s.environment = env.forBody snap.sites ∧ FromText snap file target.name s :=
  (lookup h).atWorker same

def fileContext (files : Vive.Source.Files) (file : String) :=
  Vive.Source.bodyContext (some file) (files.frameImports.getD file {}) (preparation files file)

def FileBody (files : Vive.Source.Files) (file proc : String) (s : Frame.Source) :=
  ∃ text, files.texts.lookup file = some text ∧ s.environment = (fileContext files file).lexical ∧
    FromText (snapshot files file text) file proc s

theorem document_source {prepare : String → α → β} (found : (indexDocuments inputs prepare)[file]? = some doc) :
    ∃ text, inputs.lookup file = some text ∧ (file,text) ∈ inputs ∧ doc.get = prepare file text := by
  rw [indexDocuments,Vive.Analysis.Associations.lookup_indexBy] at found
  obtain ⟨⟨path,text⟩,hit,rfl⟩ := Option.map_eq_some'.mp found
  have same : path = file := by simpa using List.find?_some hit
  subst path
  refine ⟨text,?_,List.mem_of_find?_eq_some hit,rfl⟩
  rw [← Vive.Analysis.Associations.lookup_table]
  exact (Vive.Analysis.Associations.lookup_indexBy Prod.fst Prod.snd inputs file).trans (by rw [hit]; rfl)

/-- The declaration comes from parsing the captured files. Its type names
    come from the same lexical interface as the forward header reader. -/
theorem file_header (cert : Physical.Certificate (fileCatalog files p) q) :
    ∃ ms m d worker, files.modules = .ok ms ∧ m ∈ ms ∧ m.file = some q.decl.origin ∧ d ∈ m.declarations ∧
      d.header.location = q.decl.location ∧ Physical.header d = .ok worker ∧
      cert.source.environment = (files.preparedFrames.getD q.decl.origin {}).localScope
        (files.frameImports.getD q.decl.origin {}) := by
  obtain ⟨ms,m,d,worker,read,mem,file,decl,site,parsed,_⟩ := cert.retained
  refine ⟨ms,m,d,worker,read,mem,file,decl,site,parsed,?_⟩
  obtain ⟨_,lookup,_⟩ := cert.scope
  simp only [fileCatalog,FileSource.catalog,Catalog.ofProgram] at lookup
  obtain ⟨_,_,made⟩ := bind_ok lookup
  exact (congrArg Prod.fst (Except.ok.inj made)).symm

theorem file_frame (ok : (fileCatalog files p).lookup n = .ok (some s)) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ (Synthetic s ∨ ∃ proc, Requested n s proc ∧ FileBody files q.decl.origin proc s) := by
  unfold fileCatalog FileSource.catalog at ok
  obtain ⟨q,member,rfl,r,cell,rfl⟩ := catalog_retained ok
  dsimp only at cell
  obtain ⟨provider,_,cell⟩ := bind_ok cell
  split at cell
  · cases cell
  obtain ⟨_,_,cell⟩ := bind_ok cell
  split at cell
  · cases cell
  obtain ⟨_,_,cell⟩ := bind_ok cell
  obtain ⟨slices,_,cell⟩ := bind_ok cell
  rcases projection_origin cell with synthetic | ⟨proc,lookup,worker,name,same,origin,body⟩
  · exact ⟨q,member,rfl,.inl synthetic⟩
  refine ⟨q,member,rfl,.inr ⟨proc.name,name,?_⟩⟩
  rw [←origin]
  split at body
  · rename_i doc found
    obtain ⟨entry,slot,prepared⟩ := Option.bind_eq_some.mp found
    obtain ⟨text,retained,_,made⟩ := document_source slot
    rw [made] at prepared
    obtain ⟨frame,picked,prepared⟩ := Option.bind_eq_some.mp prepared
    split at prepared
    · cases prepared
    cases prepared
    change files.texts.lookup lookup.origin = some text at retained
    have actual : preparation files lookup.origin = frame := by
      unfold preparation
      simp only [retained,Option.bind_some]
      exact congrArg (fun f => f.getD {}) picked
    refine ⟨text,retained,?_⟩
    unfold fileContext snapshot
    rw [actual]
    exact payload body same
  · cases body

end ViveProofs.Parser.Layout.Retained
