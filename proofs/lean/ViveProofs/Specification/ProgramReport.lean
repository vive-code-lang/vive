-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Supplied
import ViveProofs.Surface.Entry
import Vive.Compiler.Coverage.Program
import ViveProofs.Packages.Pipeline

/-! The compiler's sourceProgram claim carries the same source interpretation
    and selection witness as the specification reader. -/
namespace ViveProofs.Specification
open Vive.Core Vive.Compiler
open Correspondence

private theorem reader_input (p : Checked) (e : Coverage.Evidence) : (e.reader p).input = p := by
  cases e <;> rfl

private theorem lookup_name (p : Checked) (t : CheckedProc) (found : p.procedure name = .ok t) :
    t.decl.name = name := by
  unfold Checked.procedure at found
  cases look : p.findProc? name with
  | none => rw [look] at found; contradiction
  | some q =>
    rw [look] at found
    cases Except.ok.inj found
    exact (findDecl?_member look).2

/-- A successful specification selection for the same checked input, with a
    concrete local body at its root. -/
def ReportsProgram (p : Checked) (e : Coverage.Evidence) (root : String) : Prop :=
  ∃ s, Surface.select p (e.reader p).src (e.reader p).catalog root = .ok s ∧
    ∃ target, s.graph.procedure root = .ok target ∧
      (target.decl.params.isEmpty && !target.decl.isMethod && target.decl.nativeLeaf.isNone)

private theorem reports_iff (p : Checked) (e : Coverage.Evidence)
    (sel : p.rootReader.select root = .ok (graph,named)) (target : CheckedProc)
    (found : graph.procedure root = .ok target) :
    (e.reader p).ProgramValidated graph named target ↔ ReportsProgram p e root := by
  have same := lookup_name graph target found
  have prepared : p.prepareRoots root = .ok (graph,named) := sel
  unfold Reader.ProgramValidated ReportsProgram
  rw [same,reader_input]
  constructor
  · rintro ⟨local_,v,valid,w,expanded⟩
    let s : Surface.Selected p (e.reader p).src (e.reader p).catalog root :=
      ⟨graph,named,prepared,v,valid,w,expanded⟩
    exact ⟨s,s.replay,target,found,local_⟩
  · rintro ⟨⟨g,ns,prep,v,valid,w,expanded⟩,_,t,ok,local_⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (prep.symm.trans prepared))
    cases Except.ok.inj (ok.symm.trans found)
    exact ⟨local_,v,valid,w,expanded⟩

/-- For a concrete entry its full or compact JSON claim agrees with the
    spec reader on the original requested name and the same catalog. -/
theorem sourceProgram_iff (done : Coverage.entries p roots evidence brief = .ok output)
    (at_ : roots[i]? = some q) (concrete : (q.decl.params.isEmpty && !q.decl.isMethod) = true) :
    Coverage.programVerdict? output i = some (.string "proved") ↔ ReportsProgram p evidence q.decl.name := by
  obtain ⟨g,ns,t,sel,found,verdict⟩ := Coverage.entries_sourceProgram done at_ concrete
  exact verdict.trans (reports_iff p evidence sel t found)

theorem inventoryProgram_iff (done : Coverage.inventory p owned evidence = .ok output)
    (at_ : (Coverage.inventoryEntries p owned)[i]? = some q) :
    Coverage.programVerdict? output i = some (.string "proved") ↔ ReportsProgram p evidence q.decl.name := by
  apply sourceProgram_iff (brief := true) done at_
  have mem := List.mem_of_getElem? at_
  have ok := (List.mem_filter.mp mem).2
  simp only [Bool.and_eq_true,Typing.body] at *
  exact ⟨ok.2,ok.1.2.2⟩

theorem namedProgram_iff (done : Coverage.report p (some name) origin evidence = .ok output)
    (found : p.procedure name = .ok q) (concrete : (q.decl.params.isEmpty && !q.decl.isMethod) = true) :
    Coverage.programVerdict? output 0 = some (.string "proved") ↔ ReportsProgram p evidence name := by
  rw [← lookup_name p q found]
  unfold Coverage.report at done
  simp [found] at done
  exact sourceProgram_iff (roots := [q]) done rfl concrete

/-- A source-program verdict for an admitted file reconstructs its actual
    source translation, including the selected original and compiled graph. -/
theorem ReportsProgram.file (proved : ReportsProgram p (.standalone (some files)) root)
    (loaded : fromFiles files configure = .ok p) :
    ∃ t, Surface.certify files root configure = .ok t := by
  obtain ⟨s,_,_⟩ := proved
  let t : Surface.Translation files root configure := ⟨p,loaded,s⟩
  exact ⟨t,t.replay⟩

theorem ReportsProgram.package (proved : ReportsProgram p (.package units sources) root)
    (linked : Package.link units = .ok p) :
    ∃ t, Packages.certify units sources root = .ok t := by
  obtain ⟨s,ok,_⟩ := proved
  change Surface.select p (Selection.packages units) (packageCatalog sources p units) root = .ok s at ok
  refine ⟨⟨p,linked,s⟩,?_⟩
  unfold Packages.certify
  split
  · rename_i why h
    cases h.symm.trans linked
  · rename_i input h
    cases Except.ok.inj (h.symm.trans linked)
    rw [ok]; rfl

private theorem checked_file (loaded : fromFiles files configure = .ok p) :
    ∃ source, Vive.Core.check source = .ok p := by
  obtain ⟨_,_,loaded⟩ := Result.bind_ok loaded
  obtain ⟨_,_,loaded⟩ := Result.bind_ok loaded
  obtain ⟨source,_,loaded⟩ := Result.bind_ok loaded
  exact ⟨source,loaded⟩

private theorem inventory_local {i : Nat} (accepted : Vive.Core.check source = .ok p)
    (at_ : (Coverage.inventoryEntries p owned)[i]? = some q) :
    p.findProc? q.decl.name = some q ∧ q.decl.nativeLeaf = none := by
  obtain ⟨mem,active⟩ := List.mem_filter.mp (List.mem_of_getElem? at_)
  simp only [Bool.and_eq_true,Typing.body] at active
  exact ⟨findDecl?_named (check_unique accepted) mem,by simpa using active.1.2.1⟩

/-- A concrete local source entry stays local and concrete after a
    validated selection, so the claim reflects precisely that selection. -/
theorem ReportsProgram.of_selected (checked : Vive.Core.check source = .ok p)
    (original : p.findProc? root = some q) (local_ : q.decl.nativeLeaf = none)
    (s : Surface.Selected p (evidence.reader p).src (evidence.reader p).catalog root) :
    ReportsProgram p evidence root :=
  ⟨s,s.replay,s.concrete checked original local_⟩

theorem ReportsProgram.iff_select (checked : Vive.Core.check source = .ok p)
    (original : p.findProc? root = some q) (local_ : q.decl.nativeLeaf = none) :
    ReportsProgram p evidence root ↔
      (Surface.select p (evidence.reader p).src (evidence.reader p).catalog root).isOk := by
  constructor
  · rintro ⟨s,ok,_⟩
    rw [ok]; rfl
  · cases Surface.select p (evidence.reader p).src (evidence.reader p).catalog root with
    | error _ => intro ok; contradiction
    | ok s => exact fun _ => .of_selected checked original local_ s

/-- Read exports[i].proofs.sourceProgram.status on an inventory built
    from the captured files. It is proved exactly when their source
    translation reader succeeds for the procedure at ordinal i. -/
theorem fileProgram_iff (loaded : fromFiles files configure = .ok p)
    (done : Coverage.inventory p owned (.standalone (some files)) = .ok output)
    (at_ : (Coverage.inventoryEntries p owned)[i]? = some q) :
    Coverage.programVerdict? output i = some (.string "proved") ↔
      (Surface.certify files q.decl.name configure).isOk := by
  rw [inventoryProgram_iff done at_]
  constructor
  · intro status
    obtain ⟨_,s⟩ := status.file loaded
    rw [s]; rfl
  · cases Surface.certify files q.decl.name configure with
    | error _ => intro fail; contradiction
    | ok s =>
      intro _
      obtain ⟨_,accepted⟩ := checked_file loaded
      obtain ⟨original,local_⟩ := inventory_local accepted at_
      have choice := s.selected
      rw [Except.ok.inj (s.loaded.symm.trans loaded)] at choice
      exact .of_selected accepted original local_ choice

private theorem retained_reader {o : Supplied.Origin} {input : Coverage.FileInput}
    (keep : o.retains input catalog) :
    (input.evidence.reader input.program).src = Selection.standalone input.program ∧
      (input.evidence.reader input.program).catalog = catalog := by
  cases o with
  | provider => rw [keep]; exact ⟨rfl,rfl⟩
  | surface =>
    obtain ⟨files,has,rfl⟩ := keep
    rw [has]; exact ⟨rfl,rfl⟩

/-- Recover the selection on a client with its captured paths, lexical
    documents and any explicit provider. -/
theorem ReportsProgram.capture (s : Supplied.Snapshot o) (compiled : s.compile = .ok input)
    (proved : ReportsProgram input.program input.evidence root) :
    ∃ t, Supplied.certify s root = .ok t := by
  obtain ⟨catalog,keep⟩ := s.retained compiled
  obtain ⟨src,cat⟩ := retained_reader keep
  unfold ReportsProgram at proved
  rw [src,cat] at proved
  obtain ⟨v,_,_⟩ := proved
  let t : Supplied.Translation s root := ⟨input,compiled,catalog,keep,v⟩
  exact ⟨t,t.replay⟩

private theorem checked_provider {supplier : Coverage.ProviderSource}
    (given : supplier.bind graph = .ok input) : ∃ raw, Vive.Core.check raw = .ok input.program := by
  simp only [Coverage.ProviderSource.bind,pure_bind] at given
  split at given
  · obtain ⟨_,_,given⟩ := Result.bind_ok given
    split at given
    all_goals
      obtain ⟨_,_,given⟩ := Result.bind_ok given
      obtain ⟨p,ok,given⟩ := Result.bind_ok given
      obtain ⟨_,_,given⟩ := Result.bind_ok given
      cases given
      obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      obtain ⟨x,_,ok⟩ := Result.bind_ok ok
      exact ⟨x,ok⟩
  · contradiction

private theorem checked_capture (s : Supplied.Snapshot o) (run : s.compile = .ok input) :
    ∃ raw, Vive.Core.check raw = .ok input.program := by
  cases o with
  | surface =>
    obtain ⟨files,_,loaded,_⟩ := Supplied.Snapshot.standalone run
    exact checked_file loaded
  | provider =>
    rw [Supplied.Snapshot.compile] at run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    exact checked_provider run

/-- Every actual supplied-client or source-only capture reports exactly
    the verdict of its translation reader on each inventory entry. -/
theorem captureProgram_iff (s : Supplied.Snapshot o) (run : s.compile = .ok input)
    (done : Coverage.inventory input.program owned input.evidence = .ok output)
    (at_ : (Coverage.inventoryEntries input.program owned)[i]? = some q) :
    Coverage.programVerdict? output i = some (.string "proved") ↔
      (Supplied.certify s q.decl.name).isOk := by
  rw [inventoryProgram_iff done at_]
  constructor
  · intro proof_
    obtain ⟨_,ok⟩ := proof_.capture s run
    rw [ok]; rfl
  · cases Supplied.certify s q.decl.name with
    | error _ => intro failed; contradiction
    | ok t =>
      intro _
      obtain ⟨_,accepted⟩ := checked_capture s run
      obtain ⟨original,local_⟩ := inventory_local accepted at_
      have sel := t.selected
      obtain ⟨src,cat⟩ := retained_reader t.evidence
      rw [← src,← cat,Except.ok.inj (t.compiled.symm.trans run)] at sel
      exact .of_selected accepted original local_ sel

end ViveProofs.Specification
