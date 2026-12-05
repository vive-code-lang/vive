-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Framed.Headers
import ViveProofs.Parser.Layout.Retained.Physical

/-! Locate the defining framed body behind a member of the selected
    instance graph. Lookup follows its original definition name, then
    specializes with the instance's type arguments. The retained layout
    and the lexical command reading use the same token stream. -/
namespace ViveProofs.Framed
open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Framed
open Parser.Layout
open Vive.Core (Checked CheckedProc)
open Vive.Compiler.Package (Admitted)

def FileDefinition (read : Retained.SnapshotReader) (files : Vive.Source.Files) (input : Checked) (n : String) (s : Frame.Source) :=
  ∃ q ∈ input.procs, q.decl.name = n ∧ ∃ proc, Retained.Requested n s proc ∧ Retained.FileEntry read files q.decl.origin proc s

def PackageDefinition (read : Retained.SnapshotReader) (units : List Admitted) (input : Checked) (n : String) (s : Frame.Source) :=
  ∃ q ∈ input.procs, q.decl.name = n ∧ ∃ a, Retained.publisher units n = some a ∧
    ∃ proc, Retained.Requested n s proc ∧ Retained.PackageEntry read a q.decl.origin proc s

abbrev InFile := FileDefinition Retained.FromText
abbrev InPackage := PackageDefinition Retained.FromText

def Located (at_ : String → Frame.Source → Prop) (named : Selection.Names) (n : String) (s : Frame.Source) :=
  ∃ inst raw, Selection.instanceOf named n = some inst ∧ at_ inst.name raw ∧ s = {raw with inst := inst.types}

/-- Capture the selected body at its physical row, after applying an
    instance's type arguments. The layout reader and token interpreter
    consequently address the very same block. -/
theorem located_header (retained : Retained.FromText text file proc raw)
    (selected : s = {raw with inst := args}) :
    ∃ r h, Retained.AuthoredAt text file ⟨s.environment.codes,s.environment.shapes.product?⟩ r h s.body := by
  subst s
  exact retained.authored

theorem located_payload (retained : Retained.Payload snap file proc raw)
    (selected : s = {raw with inst := args}) :
    (∃ r h, Retained.AuthoredAt snap file ⟨s.environment.codes,s.environment.shapes.product?⟩ r h s.body) ∨
      ∃ head block, CoreSyntax.Embedded.AtRows snap.text file (Retained.parentDecl s) s.body.tokens head block := by
  subst s
  exact retained.authored

theorem located_block (retained : Retained.Registered unit file proc raw)
    (selected : s = {raw with inst := args}) :
    ∃ d ∈ unit.unit.declarations.toList, unit.bodies[Retained.site d]? = some s.body ∧
      (s.enclosing.map Prod.fst).getD s.declaration = d := by
  subst s
  exact retained.source

/-- The original retained worker and its concrete instantiation. -/
theorem lexical_source {catalog : Catalog} (found : (Whole.read catalog named n).map retained = .ok (some s)) :
    ∃ inst raw, Selection.instanceOf named n = some inst ∧ catalog.lookup inst.name = .ok (some (.framed raw)) ∧
      retained (some (.framed raw)) = some raw ∧ s = {raw with inst := inst.types} := by
  unfold Whole.read at found
  split at found
  · rename_i inst hit
    cases lookup : catalog.lookup inst.name with
    | error _ => rw [lookup] at found; cases found
    | ok value =>
      rw [lookup] at found
      cases value with
      | none => cases found
      | some a =>
        cases a with
        | value _ => cases found
        | framed raw =>
          refine ⟨inst,raw,hit,lookup,?_⟩
          change Except.ok (retained (some (.framed {raw with inst := inst.types}))) = Except.ok (some s) at found
          unfold retained at found
          dsimp only at found
          split at found
          · cases found
          · rename_i regular
            exact ⟨by simp [retained,regular], (Option.some.inj (Except.ok.inj found)).symm⟩
  · cases found

theorem selection_source {catalog : Catalog} (found : (Whole.read catalog named n).map retained = .ok (some s)) :
    ∃ inst raw, Selection.instanceOf named n = some inst ∧ catalog.lookup inst.name = .ok (some (.framed raw)) ∧
      s = {raw with inst := inst.types} := by
  obtain ⟨inst,raw,where_,look,_,rfl⟩ := lexical_source found
  exact ⟨inst,raw,where_,look,rfl⟩

private theorem original (known : retained (some (.framed s)) = some s) : ¬Retained.Synthetic s := by
  rintro ⟨b,none_,rfl⟩
  exact ((retained_iff _).mp known).2 b rfl none_

variable {input : Checked}

theorem file_source (found : (Whole.read (fileCatalog files input) named n).map retained = .ok (some s))
    (logical : Retained.Logical s) : Located (InFile files input) named n s := by
  obtain ⟨inst,raw,where_,look,rfl⟩ := selection_source found
  exact ⟨inst,raw,where_,Retained.file_origin look logical,rfl⟩

theorem package_source (found : (Whole.read (packageCatalog units input images) named n).map retained = .ok (some s))
    (logical : Retained.Logical s) : Located (InPackage units input) named n s := by
  obtain ⟨inst,raw,where_,look,rfl⟩ := selection_source found
  exact ⟨inst,raw,where_,Retained.package_origin look logical,rfl⟩

/-- The original layout tokens, its structured body and the concrete
    worker reached by the graph use one checked lexical reading. -/
def Interpreted (s : Frame.Source) (ctx : Selection.Context) (graph : Checked) (n : String) (q : CheckedProc) :=
  ∃ actual, graph.findProc? n = some actual ∧ ∃ b : Body s ctx graph actual, q = b.proc ∧ b.Properties ∧
    ∃ rows flow p, (∃ start : Mark "{", ∃ stop : Mark "}", ∃ eof : Mark "<eof>",
      s.body.tokens.toList = start.val :: spell rows ++ [stop.val, eof.val]) ∧
      shape rows = .ok flow ∧ meaning s actual.decl.origin flow = .ok p ∧
      p.script s ctx.linked actual.decl.name actual.decl.origin = .ok b.script

variable {v : Selection.Validation src input graph named root}

theorem interpreted {whole : Whole.Certificate catalog v} (c : Certificate whole)
    (hit : c.meaning.findProc? n = some q) (found : (Whole.read catalog named n).map retained = .ok (some s)) :
    Interpreted s v.context graph n q := by
  obtain ⟨actual,live,b,eq,properties⟩ := c.properties hit found
  exact ⟨actual,live,b,eq,properties,b.source⟩

theorem file_definition {whole : Whole.Certificate (fileCatalog files input) v} (c : Certificate whole)
    (hit : c.meaning.findProc? n = some q) (found : (Whole.read (fileCatalog files input) named n).map retained = .ok (some s))
    (logical : Retained.Logical s) : Located (InFile files input) named n s ∧ Interpreted s v.context graph n q :=
  ⟨file_source found logical,interpreted c hit found⟩

theorem package_definition {whole : Whole.Certificate (packageCatalog units input images) v} (c : Certificate whole)
    (hit : c.meaning.findProc? n = some q)
    (found : (Whole.read (packageCatalog units input images) named n).map retained = .ok (some s))
    (logical : Retained.Logical s) : Located (InPackage units input) named n s ∧ Interpreted s v.context graph n q :=
  ⟨package_source found logical,interpreted c hit found⟩

/-- A selected lexical worker has an authored parent block in the
    actual input. This covers logical rows, embedded physical frame
    blocks and registered bodies of prepared mixed modules. -/
theorem file_frame {whole : Whole.Certificate (fileCatalog files input) v} (c : Certificate whole)
    (hit : c.meaning.findProc? n = some q) (found : (Whole.read (fileCatalog files input) named n).map retained = .ok (some s)) :
    Located (FileDefinition Retained.Payload files input) named n s ∧ Interpreted s v.context graph n q := by
  refine ⟨?_,interpreted c hit found⟩
  obtain ⟨inst,raw,where_,look,lexical,rfl⟩ := lexical_source found
  obtain ⟨d,mem,key,origin⟩ := Retained.file_frame look
  exact ⟨inst,raw,where_,⟨d,mem,key,origin.resolve_left (original lexical)⟩,rfl⟩

theorem package_frame {whole : Whole.Certificate (packageCatalog units input images) v} (c : Certificate whole)
    (hit : c.meaning.findProc? n = some q)
    (found : (Whole.read (packageCatalog units input images) named n).map retained = .ok (some s)) :
    Located (PackageDefinition Retained.Payload units input) named n s ∧ Interpreted s v.context graph n q := by
  refine ⟨?_,interpreted c hit found⟩
  obtain ⟨inst,raw,where_,look,lexical,rfl⟩ := lexical_source found
  obtain ⟨d,mem,key,a,publisher,origin⟩ := Retained.package_frame look
  exact ⟨inst,raw,where_,⟨d,mem,key,a,publisher,origin.resolve_left (original lexical)⟩,rfl⟩

end ViveProofs.Framed
