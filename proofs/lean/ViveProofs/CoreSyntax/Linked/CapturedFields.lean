-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.PublicFields
import ViveProofs.CoreSyntax.File.Owner
import ViveProofs.Diagnostics.Captured.Physical
import ViveProofs.Surface.Files

/-! An ordinary physical worker in a captured file has a lexical
    source signature before module linking. Its foreign branded
    fields retain their exposure proof at compiler admission. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Files Module)
open Vive.Frontend (declarations SourceDeclarations)
open ViveProofs.Diagnostics
open Captured (Textual)

def LocalFields (path : String) (m : Module) :=
  m.file = some path ∧ ∀ d ∈ m.declarations.toList, Physical d.header.words → Canonical d

private theorem local_ (cond : File.direct text) (orig : File.Original prep)
    (parse : Vive.Source.parseCore text (some path) imports prep = .ok m) : LocalFields path m :=
  ⟨File.parseCore_path cond orig parse,fun _ => procedure_fields cond orig parse⟩

theorem parseAt_original (input : Textual files path text) (parse : Captured.parseAt files path text = .ok m) :
    ∃ imports prep, File.Original prep ∧ Vive.Source.parseCore text (some path) imports prep = .ok m := by
  unfold Captured.parseAt at parse
  cases hit : files.frameImports[path]? <;> simp only [hit] at parse
  · rw [File.parse_standalone input.format] at parse
    exact ⟨_,none,File.Original.none,parse⟩
  · exact ⟨_,_,input.cache.resolve_left (by simp [hit]),parse⟩

theorem parseAt_local (input : Textual files path text) (parse : Captured.parseAt files path text = .ok m) : LocalFields path m := by
  obtain ⟨_,_,cache,read⟩ := parseAt_original input parse
  exact local_ (Bool.and_eq_true_iff.mp input.format).2 cache read

theorem local_linked (h : LocalFields path m) (link : Captured.Linked m unit) : LocalFields path unit := by
  refine ⟨link.file.trans h.1,?_⟩
  intro d mem kind q proc
  obtain ⟨before,here,corr⟩ := link.each d mem
  have well := h.2 before here (corr.form (by simp [proc]) kind)
  have frame := corr.frame
  rw [proc] at frame
  cases p : before.procedure
  · simp [p] at frame
  · simp [p] at frame
    rw [frame]
    exact well _ p

theorem moduleAt_local (input : Textual files path text) (read : files.moduleAt path text = .ok unit) : LocalFields path unit := by
  obtain ⟨raw,parse,link⟩ := Captured.moduleAt input.toReads read
  exact local_linked (parseAt_local input parse) link

theorem loaded (read : Surface.OrderedModules files modules) (src : (path,text) ∈ files.texts) :
    ∃ m ∈ modules, files.moduleAt path text = .ok m := by
  have here := List.mem_map_of_mem (f := fun (p,t) => files.moduleAt p t) src
  rw [read] at here
  obtain ⟨m,mem,eq⟩ := List.mem_map.mp here
  exact ⟨m,mem,eq.symm⟩

def Guarded (files : Files) (select : String → String → Prop) (ms : List Module) (out : SourceDeclarations) :=
  ∃ v, ∀ path text, (path,text) ∈ files.texts → select path text →
    ∃ m ∈ ms, files.moduleAt path text = .ok m ∧ m.file = some path ∧
      ∀ d ∈ m.declarations.toList, Physical d.header.words →
        ∃ p ∈ out.program.procs, p.origin = path ∧ Nonempty (Worker v m d p) ∧ ForeignFields ms path v p

theorem guarded {select : String → String → Prop} (read : Surface.OrderedModules files ms) (done : declarations ms = .ok out)
    (region : ∀ path text, (path,text) ∈ files.texts → select path text → Textual files path text) :
    Guarded files select ms out := by
  obtain ⟨v,every⟩ := declarations_visible done
  refine ⟨v,fun path text src ok => ?_⟩
  obtain ⟨m,mem,at_⟩ := loaded read src
  obtain ⟨same,lexical⟩ := moduleAt_local (region path text src ok) at_
  refine ⟨m,mem,at_,same,fun d where_ phy => ?_⟩
  obtain ⟨p,exists_,⟨w⟩,safe⟩ := every _ mem _ where_ phy (lexical _ where_ phy)
  exact ⟨p,exists_,by rw [w.typed.lexical.1,w.path,same]; rfl,⟨w⟩,by simpa [same] using safe⟩

def Admission (files : Files) (select : String → String → Prop)
    (configure : Vive.Core.Program → Vive.Core.Result Vive.Core.Program) (checked : Vive.Core.Checked) :=
  ∃ ms out program, Surface.OrderedModules files ms ∧ declarations ms = .ok out ∧ Guarded files select ms out ∧
    configure out.program = .ok program ∧ Vive.Core.check program = .ok checked

theorem admission {select : String → String → Prop} (done : Vive.Compiler.fromFiles files configure = .ok checked)
    (region : ∀ path text, (path,text) ∈ files.texts → select path text → Textual files path text) :
    Admission files select configure checked := by
  obtain ⟨_,_,_,read,front,setup,accept⟩ := (Surface.admit_iff ..).mp done
  exact ⟨_,_,_,read,front,guarded read front region,setup,accept⟩

theorem fromFiles_visible (done : Vive.Compiler.fromFiles files configure = .ok checked) :
    Admission files (Textual files) configure checked := admission done (fun _ _ _ h => h)

end ViveProofs.CoreSyntax.Linked

