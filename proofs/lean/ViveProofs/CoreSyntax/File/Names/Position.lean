-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Position
import ViveProofs.CoreSyntax.File.Names.Original
import ViveProofs.Diagnostics.Captured.Targets
import ViveProofs.CoreSyntax.Layouts.Order

/-! Nominal resolution preserves each procedure's row indices, label
    definitions and opcodes. A literal fault retains every token. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Vive.Surface.Frame (TypeNames)
open ViveProofs.Diagnostics

def coordinates (ln : Line) := (ln.file,ln.number,ln.column)

namespace Names

theorem opening_coords (env : TypeNames) (sig : d.procedure = some p) :
    coordinates (env.declaration d).header = coordinates d.header := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,span_eq,pure_bind]
  split <;> rfl

structure Row (original revised : Line) : Prop where
  coords : coordinates revised = coordinates original
  words : Captured.Same original.words revised.words

private theorem unchanged (x : Line) : Row x x := ⟨rfl,.refl _⟩

private def row (slot call : String → String) (x : Line) : Line :=
  {x with content := .text (match x.words with
    | "locals"::xs => "locals"::xs.map slot
    | ws => Id.run (Targets.mapApplications ws (pure ∘ call)))}

private theorem renamed (slot call : String → String) (x : Line) : Row x (row slot call x) := by
  refine ⟨rfl,?_⟩
  unfold row
  split
  · rename_i ws found
    rw [found]
    have no : "locals".endsWith ":" = false := by
      cases same : "locals".endsWith ":"
      · rfl
      · obtain ⟨p,eq⟩ := (Text.endsWith_iff _ _).mp same
        have rev := congrArg List.reverse eq
        rw [List.reverse_append] at rev
        change 's'::_ = ':'::_ at rev
        exact absurd (List.cons.inj rev).1 (by decide)
    constructor <;> simp [Captured.opcode,Captured.command,Line.words,Instruction.words,statement,no]
    intro k d eq
    subst k
    exact (d.different "locals" (by decide) (by decide) rfl).elim
  · exact Captured.application ..

theorem body_rows (env : TypeNames) (d : Declaration) :
    Layouts.Matches Row d.body.toList (env.coreBody d).body.toList := by
  unfold TypeNames.coreBody
  dsimp only
  split
  · exact .refl unchanged _
  split
  · change Layouts.Matches Row _ (d.body.map (row _ _)).toList
    rw [Array.toList_map]
    exact .map (renamed _ _) _
  · exact .refl unchanged _

theorem body_index {i : Nat} (env : TypeNames) (hit : (env.coreBody d).body[i]? = some ln) :
    ∃ x, d.body[i]? = some x ∧ Row x ln := by
  obtain ⟨x,pos,s⟩ := (body_rows env d).index (i := i) (by simpa using hit)
  exact ⟨x,by simpa using pos,s⟩

end Names

theorem NamedSite.original (site : NamedSite types file rows d) :
    ∃ raw, Site file rows raw ∧ types.coreBody (types.declaration raw) = d ∧
      coordinates d.header = coordinates raw.header ∧
      ∀ (i : Nat) ln, d.body[i]? = some ln → ∃ src, raw.body[i]? = some src ∧ Names.Row src ln := by
  obtain ⟨raw,source,rfl⟩ := site
  obtain ⟨_,_,_,_,_,_,int,_⟩ := show Site file rows raw from source
  obtain ⟨p,sig,_⟩ := int.declared
  refine ⟨raw,source,rfl,by rw [Names.header,Names.opening_coords types sig],?_⟩
  intro i ln hit
  simpa only [Names.body types sig] using Names.body_index types hit

theorem NamedSite.fault {i : Nat} (site : NamedSite types file rows d) (doc : Document text rows stop)
    (hit : d.body[i]? = some ln) (cmd : (statement ln.words).2 = ["fault"]) :
    ∃ raw src, Site file rows raw ∧ At text file rows raw.header ∧ coordinates d.header = coordinates raw.header ∧
      raw.body[i]? = some src ∧ At text file rows src ∧ coordinates ln = coordinates src ∧ ln.words = src.words := by
  obtain ⟨raw,source,_,opening,body⟩ := site.original
  obtain ⟨ln0,member,coords,words⟩ := body i ln hit
  obtain ⟨head,_,_,_,where_⟩ := source.positions doc
  have line_ : ln0 ∈ raw.body.toList := List.mem_of_getElem? (by simpa using member)
  exact ⟨raw,ln0,source,head,opening,member,(where_ _ line_).1,coords,words.explicit_ cmd⟩

end ViveProofs.CoreSyntax.File
