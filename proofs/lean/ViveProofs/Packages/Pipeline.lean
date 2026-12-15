-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Packages
import ViveProofs.Parser.Layout.Retained.Packages
import ViveProofs.Packages.Enumeration
import ViveProofs.Surface.Frontend

/-! A package links original units before selecting a concrete entry. The
    validator reads the nominal layouts and definitions from those original
    units, including definitions shared across a diamond of dependencies. -/
namespace ViveProofs.Packages

open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

/-- Evidence from the original package images and separately retained source
    snapshots. It records the actual linker result before selecting the root. -/
structure Translation (units : List Package.Unit) (sources : List Package.Admitted) (root : String) where
  input : Checked
  linked : Package.link units = .ok input
  selected : Surface.Selected input (Selection.packages units) (packageCatalog sources input units) root

/-- Link, specialize, and check the same images and catalog as the package
    coverage query. The first error of the corresponding stage is returned. -/
def certify (units : List Package.Unit) (sources : List Package.Admitted) (root : String) :
    Result (Translation units sources root) := do
  match h : Package.link units with
  | .error e => throw e
  | .ok input =>
    let selected ← Surface.select input (Selection.packages units) (packageCatalog sources input units) root
    return ⟨input,h,selected⟩

/-- A nominal layout is present exactly when one original unit supplied it.
    Multiple declarations of the same name therefore agree on every field,
    including permissions, allocators, origins, and host destructor bindings. -/
private theorem layout_iff {r : Record} (h : Selection.Records (Selection.packages units).records records) :
    records.find? (·.name == r.name) = some r ↔ ∃ u ∈ units, r ∈ u.records := by
  have exact_ : r ∈ (Selection.packages units).records ↔ ∃ u ∈ units, r ∈ u.records := by
    simp only [Selection.packages, mem_eraseDups, List.mem_flatMap]
  exact ⟨fun found => exact_.mp (List.mem_of_find?_eq_some (h.2 r (List.mem_of_find?_eq_some found))),
    fun origin => h.1 r (exact_.mpr origin)⟩

/-- Each linked and each specialized layout is exactly the corresponding
    original nominal declaration, even if it occurs in several units. -/
theorem Translation.layout (t : Translation units sources root) (r : Record) :
    (t.input.records.find? (·.name == r.name) = some r ↔ ∃ u ∈ units, r ∈ u.records) ∧
    (t.selected.graph.records.find? (·.name == r.name) = some r ↔ ∃ u ∈ units, r ∈ u.records) :=
  ⟨layout_iff t.selected.selection.records.1, layout_iff t.selected.selection.records.2⟩

/-- Each named worker has an original member at its selected instance, either
    a checked definition or its opaque declaration. Its interpretation and
    selected instruction graph are paired in the whole-program certificate. -/
theorem Translation.definition (t : Translation units sources root)
    (found : t.selected.graph.findProc? name = some q)
    (selected : Selection.instanceOf t.selected.named name = some i) :
    ∃ raw m, Selection.MemberSource units i.name raw ∧ m ∈ t.selected.whole.members ∧
      t.selected.whole.meaning.findProc? name = some m.proc ∧ m.actual = q ∧
      Selection.Original t.selected.selection.context i raw m.chosen := by
  obtain ⟨raw, m, _, member, source, target, origin, _⟩ := t.selected.definition found selected
  exact ⟨raw, m, Selection.read_member origin.read, member, source, target, origin⟩

open Parser.Layout.Retained (publisher package_frame package_scope)

/-- A retained definition belongs to the first source image publishing
    the selected instance. Other workers use the checked original. -/
theorem Translation.provenance (t : Translation units sources root)
    (m : Whole.Member (packageCatalog sources t.input units) t.selected.selection) :
    (m.authored = none ∧ m.retainedCore = false ∧ m.proc = m.chosen) ∨
    ∃ i a, Selection.instanceOf t.selected.named m.proc.decl.name = some i ∧
      publisher sources i.name = some a ∧
      ((∃ s, m.authored = some (s.specialize i.types) ∧ packageCatalog sources t.input units i.name = .ok (some s)) ∨
       ∃ w : Physical.Instance (packageCatalog sources t.input units) t.selected.selection.context m.actual,
         w.key = i ∧ Physical.Interpretation w t.selected.graph m.proc) := by
  cases source : m.authored with
  | none =>
    have basis := m.basis
    rw [source] at basis
    generalize m.retainedCore = kind at basis ⊢
    generalize m.proc = proc at basis ⊢
    cases basis with
    | original => exact .inl ⟨rfl,rfl,rfl⟩
    | @physical w _ issued interpreted =>
      obtain ⟨a,picked,_⟩ := package_scope w.cert
      have linked := w.linked
      rw [Checked.findProc?_eq] at linked
      have key : w.original.decl.name = w.key.name := by simpa using List.find?_some linked
      rw [key] at picked
      exact .inr ⟨w.key,a,by rw [interpreted.name]; exact w.instance_,picked,.inr ⟨w,rfl,interpreted⟩⟩
  | some body =>
    have read := m.source
    simp only [source,Whole.read] at read
    cases hi : Selection.instanceOf t.selected.named m.proc.decl.name with
    | none => simp [hi,pure,Except.pure] at read
    | some i =>
      rw [hi] at read
      obtain ⟨surface,retained,eq⟩ := Result.bind_ok read
      obtain ⟨s,rfl,rfl⟩ := Option.map_eq_some.mp (Except.ok.inj eq)
      obtain ⟨_,_,_,a,picked,_⟩ := package_frame retained
      exact .inr ⟨i,a,rfl,picked,.inl ⟨s,rfl,retained⟩⟩

end ViveProofs.Packages
