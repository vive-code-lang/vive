-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

end ViveProofs.Specification
