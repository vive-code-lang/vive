-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

private theorem mem_eraseDups [BEq α] [LawfulBEq α] (r : α) (xs : List α) :
    r ∈ xs.eraseDups ↔ r ∈ xs := by
  have aux (xs acc : List α) : r ∈ List.eraseDups.loop xs acc ↔ r ∈ xs ∨ r ∈ acc := by
    induction xs generalizing acc with
    | nil => simp [List.eraseDups.loop]
    | cons x xs ih =>
      cases h : acc.elem x <;> simp only [List.eraseDups.loop, h, ih, List.mem_cons]
      · simp only [or_assoc, or_left_comm]
      · have hit : x ∈ acc := by simpa using h
        by_cases eq : r = x <;> simp [eq, hit]
  simpa [List.eraseDups] using aux xs []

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

private theorem catalog_origin {p : Checked} {read : CheckedProc → Result (Option Authored)}
    (found : Catalog.ofProgram p read n = .ok authored) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ read q = .ok authored := by
  let put := fun (m : Std.HashMap String (Thunk (Result (Option Authored)))) (q : CheckedProc) =>
    m.insert q.decl.name (Thunk.mk fun _ => read q)
  have aux (xs : List CheckedProc) (m : Std.HashMap String (Thunk (Result (Option Authored))))
      {a} (h : (xs.foldl put m)[n]? = some a) :
      m[n]? = some a ∨ ∃ q ∈ xs, q.decl.name = n ∧ read q = a.get := by
    induction xs generalizing m with
    | nil => exact .inl h
    | cons q xs ih =>
      rcases ih _ h with here | ⟨u,inside,hit⟩
      · by_cases eq : q.decl.name = n
        · simp only [put,eq,Std.HashMap.getElem?_insert_self,Option.some.injEq] at here
          exact .inr ⟨q,by simp,eq,by rw [←here];rfl⟩
        · exact .inl (by simpa [put,Std.HashMap.getElem?_insert,eq] using here)
      · exact .inr ⟨u,by simp [inside],hit⟩
  change Catalog.lookup (Catalog.ofProgram p read) n = _ at found
  simp only [Catalog.lookup,Catalog.ofProgram] at found
  split at found
  · rename_i hit
    rcases aux p.procs {} hit with bad | ⟨q,mem,nm,ok⟩
    · simp at bad
    · exact ⟨q,mem,nm,ok.trans found⟩
  · contradiction

/-- A retained declaration comes from a source snapshot that itself publishes
    an image member of the same name. -/
private theorem retained_origin {sources : List Package.Admitted} {p : Checked} {units : List Package.Unit}
    (retained : packageCatalog sources p units n = .ok (some authored)) :
    ∃ a ∈ sources, ∃ m ∈ a.product.image.members, m.signature.name = n := by
  unfold packageCatalog at retained
  obtain ⟨q, _, name, body⟩ := catalog_origin retained
  dsimp only at body
  split at body
  · rename_i hit
    have image := List.find?_some hit
    have member := List.mem_of_find?_eq_some hit
    obtain ⟨a, ha, he⟩ := List.mem_map.mp member
    rw [←he] at image
    simp only [List.any_eq_true, beq_iff_eq, name] at image
    exact ⟨a,ha,image⟩
  · cases body

/-- A worker in the package interpretation either executes the original
    specialized definition or belongs to a named instance with retained
    syntax. In the latter case a source snapshot supplies a package image
    that declares the instance's original name. -/
theorem Translation.provenance (t : Translation units sources root)
    (m : Whole.Member (packageCatalog sources t.input units) t.selected.selection) :
    (m.authored = none ∧ m.proc = m.chosen) ∨
    ∃ i a s, Selection.instanceOf t.selected.named m.proc.decl.name = some i ∧
      m.authored.isSome ∧ packageCatalog sources t.input units i.name = .ok (some s) ∧
      a ∈ sources ∧ ∃ decl ∈ a.product.image.members, decl.signature.name = i.name := by
  cases h : m.authored with
  | none =>
    have basis := m.basis
    rw [h] at basis
    generalize m.proc = proc at basis ⊢
    cases basis
    exact .inl ⟨rfl,rfl⟩
  | some body =>
    have read := m.source
    simp only [h,Whole.read] at read
    cases hi : Selection.instanceOf t.selected.named m.proc.decl.name with
    | none => simp [hi,pure,Except.pure] at read
    | some i =>
      cases hr : packageCatalog sources t.input units i.name with
      | error reason => simp [hi,hr,bind,Except.bind] at read
      | ok surface =>
        cases surface with
        | none => simp [hi,hr,bind,Except.bind,pure,Except.pure] at read
        | some s =>
          obtain ⟨a, ha, member⟩ := retained_origin hr
          exact .inr ⟨i,a,s,rfl,rfl,hr,ha,member⟩

end ViveProofs.Packages
