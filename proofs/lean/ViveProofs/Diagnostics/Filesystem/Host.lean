-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import ViveProofs.CoreSyntax.Comments.Effect
import ViveProofs.CoreSyntax.Linked.FileWorker
import ViveProofs.Diagnostics.Editor.Snapshot.Textual
import ViveProofs.Diagnostics.Specialization.Restored
import ViveProofs.CoreSyntax.Policy.Families.Compiler

/-! VC-018. From the host’s public loader and reported fault to the actual source-file bytes. -/
namespace ViveProofs.Diagnostics.Filesystem
open Vive.Core

open Editor (Returned)
open Editor.Capture (Bytes)
open _root_.System (FilePath)

structure Input (path : FilePath) (choices : Vive.Source.Implementations) (u : IO.RealWorld) (g : Checked) (v : IO.RealWorld) where
  files : Vive.Source.Files
  read : Returned (Vive.Source.load path (choices := choices)) u files v
  checked : Vive.Compiler.fromFiles files = .ok g

theorem load_iff : Returned (Vive.Compiler.load path (choices := choices)) u g v ↔ Nonempty (Input path choices u g v) := by
  unfold Vive.Compiler.load Vive.Compiler.checkFiles
  rw [Returned.then_]
  constructor
  · rintro ⟨files,_,read,done⟩
    obtain ⟨ok,rfl⟩ := Returned.lifted.mp done
    exact ⟨⟨files,read,Result.of_mapError ok⟩⟩
  · rintro ⟨input⟩
    exact ⟨input.files,_,input.read,Returned.lifted.mpr ⟨by rw [input.checked]; rfl,rfl⟩⟩

/-- The file was read as these exact UTF-8 bytes. The compiler sees
    the same scalars, with slash comments replaced in place. -/
def LexicalBytes (files : Vive.Source.Files) (key text : String) : Prop :=
  ∃ raw, (key,raw) ∈ files.sourceTexts ∧ Bytes key raw ∧
    CoreSyntax.Comments.Render 0 (Vive.Source.Comments.inspect raw).ranges.toList raw.toList text.toList

namespace Input
variable (h : Input path choices u g v)

theorem bytes (mem : (key,text) ∈ h.files.sourceTexts) : Bytes key text := by
  obtain ⟨_,_,_,ready,_⟩ := Editor.Capture.loadRoots h.read
  apply Editor.Capture.Reading.bytes (ready.received _ mem)
  exact Std.HashMap.getElem?_ofList_of_contains_eq_false (l := []) (by rfl)

theorem lexical (mem : (key,text) ∈ h.files.texts) : LexicalBytes h.files key text := by
  obtain ⟨_,_,_,_,view⟩ := Editor.Capture.loadRoots h.read
  rw [view,Editor.Capture.rendered,List.mem_map] at mem
  obtain ⟨⟨p,raw⟩,source,eq⟩ := mem
  cases eq
  exact ⟨raw,source,h.bytes source,CoreSyntax.Comments.view raw⟩

theorem original (mem : (key,text) ∈ h.files.texts) (raw : CoreSyntax.File.standalone text) :
    Captured.Textual h.files key text := Editor.Capture.textual h.read mem raw

theorem original_iff (mem : (key,text) ∈ h.files.texts) :
    Captured.Textual h.files key text ↔ CoreSyntax.File.standalone text :=
  ⟨(·.format),h.original mem⟩

theorem grants (raw : Captured.standalone h.files.texts) : CoreSyntax.Linked.Authority h.files pure g :=
  CoreSyntax.Linked.fromFiles_grants (fun path text mem => h.original mem (raw path text mem)) h.checked

/-- Recover the physical declaration and every lexical body row
    for a worker in the file loader's program before checking. -/
theorem physical_workers :
    ∃ modules out, Surface.OrderedModules h.files modules ∧ Vive.Frontend.declarations modules = .ok out ∧
      CoreSyntax.Linked.PhysicalWorkers h.files (fun _ text => CoreSyntax.File.standalone text) modules out ∧
      Vive.Core.check out.program = .ok g := by
  obtain ⟨ms,out,_,ordered,front,config,ok,workers⟩ :=
    CoreSyntax.Linked.physical_workers (select := fun _ text => CoreSyntax.File.standalone text) h.checked (fun _ _ => h.original)
  cases Except.ok.inj config
  exact ⟨ms,out,ordered,front,workers,ok⟩

/-- The program submitted to the checker by the file loader has
    source-backed protocol grants for each physical Core worker.
    The condition concerns the worker's file alone. -/
theorem protocols :
    ∃ modules out, Surface.OrderedModules h.files modules ∧ Vive.Frontend.declarations modules = .ok out ∧
      CoreSyntax.Protocol.Sourced h.files (fun _ text => CoreSyntax.File.standalone text) modules out ∧
      Vive.Core.check out.program = .ok g := by
  obtain ⟨ms,out,_,ordered,front,origins,config,ok⟩ :=
    CoreSyntax.Protocol.admit (select := fun _ text => CoreSyntax.File.standalone text) h.checked (fun _ _ => h.original)
  cases Except.ok.inj config
  exact ⟨ms,out,ordered,front,origins,ok⟩

/-- Every ordinary physical procedure in a captured file has its
    checked implementation and its lexical body rows. A limited
    source row therefore obtains all reviews from
    `Policy.Families.Implemented.physical`. -/
theorem policies :
    ∃ ms out, h.files.modules = .ok ms ∧ Vive.Frontend.declarations ms = .ok out ∧
      Vive.Core.check out.program = .ok g ∧
      ∀ key text, (key,text) ∈ h.files.texts → CoreSyntax.File.standalone text →
        LexicalBytes h.files key text ∧ ∃ m ∈ ms, h.files.moduleAt key text = .ok m ∧
          ∀ d ∈ m.declarations.toList, CoreSyntax.Linked.Physical d.header.words →
            ∃ w : CoreSyntax.Policy.Binding.Worker ms out g m d, w.source.origin = key ∧
              Nonempty (CoreSyntax.Linked.FileWorker text key w.authored) ∧
              CoreSyntax.Policy.Families.Implemented out.program g w.source := by
  obtain ⟨ms,ds,mods,decls,checked,workers⟩ := CoreSyntax.Policy.Binding.fromFiles h.checked
  refine ⟨ms,ds,mods,decls,checked,fun key text mem format => ?_⟩
  obtain ⟨m,member,here,every⟩ := workers key text mem (h.original mem format)
  refine ⟨h.lexical mem,m,member,here,fun d contains physical => ?_⟩
  obtain ⟨w,origin,site⟩ := every d contains physical
  exact ⟨w,origin,site,CoreSyntax.Policy.Families.checked w checked⟩

theorem document (src : Specialization.Capture h.files site) (chosen : src.snapshot = h.files) :
    LexicalBytes h.files src.path src.text ∧ (CoreSyntax.File.standalone src.text → Captured.Textual src.snapshot src.path src.text) := by
  have mem := List.mem_of_getElem? src.captured
  rw [chosen] at mem
  refine ⟨h.lexical mem,?_⟩
  intro raw; rw [chosen]; exact h.original mem raw

end Input

/-- A submitted fault came from a real read of the exact original
    bytes. The lexical view of physical Core identifies the
    sentence and declared procedure spelling in that same file. -/
def OnDisk (r : Specialization.Authored files g name args fuel policy msg) :=
  r.source.snapshot = files ∧ LexicalBytes files r.source.path r.source.text ∧
    (CoreSyntax.File.standalone r.source.text → r.atLine)

theorem host (load : Returned (Vive.Compiler.load path (choices := choices)) u g v)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg) :
    ∃ h : Input path choices u g v, ∃ src : Specialization.Authored h.files g name args fuel policy msg,
      OnDisk src ∨ src.source.snapshot = KeySources.files ∧ Nonempty (Specialization.Dependency g name) := by
  obtain ⟨h⟩ := load_iff.mp load
  obtain ⟨src,where_⟩ := Specialization.captured h.checked run fault
  rcases src.dependency where_ with own|library
  · obtain ⟨bytes,original⟩ := h.document src.source own
    exact ⟨h,src,.inl ⟨own,bytes,fun raw => src.textual (original raw)⟩⟩
  · exact ⟨h,src,.inr library⟩

theorem submitted (load : Returned (Vive.Compiler.load path (choices := choices)) u g v)
    (run : runHostObserved g name args fuel policy = .ok (report,regions)) (fault : report.fault = some msg)
    (no : ¬Nonempty (Specialization.Dependency g name)) :
    ∃ h : Input path choices u g v, ∃ src : Specialization.Authored h.files g name args fuel policy msg, OnDisk src := by
  obtain ⟨input,src,source⟩ := host load run fault
  exact ⟨input,src,source.resolve_right (fun dep => no dep.2)⟩

end ViveProofs.Diagnostics.Filesystem
