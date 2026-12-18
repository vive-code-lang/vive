-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Position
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

private theorem operands (src : statement ws = (label,op :: args))
    (rewritten : op = "field" ∨ ∃ q : LayoutQuery, op = q.op) :
    Captured.Same ws ((label.map (· ++ ":")).toList ++ op :: rest) := by
  have inert : ':' ∉ op.toList ∧ op ≠ "fault" ∧ op ∉ ["call","tail","call.isolated"] ∧
      op.toList.take 12 ≠ "call.permit[".toList := by
    rcases rewritten with rfl | ⟨q,rfl⟩
    · decide
    · cases q <;> decide
  have parsed : statement ((label.map (· ++ ":")).toList ++ op :: rest) = (label,op :: rest) := by
    cases label with
    | some _ => exact Body.statement_iff.mpr (.marked rfl)
    | none => exact Body.statement_plain inert.1
  constructor <;> simp only [Captured.opcode,Captured.command,parsed,src,List.head?_cons,Option.some.injEq]
  · exact fun bad => (inert.2.1 bad).elim
  · intro k d eq
    exact (d.different op inert.2.2.1 inert.2.2.2 eq.symm).elim

private theorem renamed (types : TypeNames) (target : String → String) (x : Line) : Row x (types.coreRow target x) := by
  refine ⟨rfl,?_⟩
  unfold TypeNames.coreRow TypeNames.mapCoreWords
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
  · generalize x.words = ws
    simp only [Line.words,Instruction.words,pure_bind]
    cases src : statement ws with
    | mk label form =>
      dsimp only
      cases form with
      | nil => exact Captured.application ..
      | cons op args =>
        dsimp only
        cases hit : types.typeOperands? op args with
        | none => exact Captured.application ..
        | some bound =>
          apply operands src
          by_cases field : op = "field"
          · exact .inl field
          cases query : LayoutQuery.fromOp? op with
          | none => simp [TypeNames.typeOperands?,TypeNames.mapTypeOperands?,field,query] at hit
          | some q => exact .inr ⟨q,LayoutQuery.fromOp?_iff.mp query⟩

theorem body_rows (env : TypeNames) (d : Declaration) :
    Layouts.Matches Row d.body.toList (env.coreBody d).body.toList := by
  unfold TypeNames.coreBody
  dsimp only
  split
  · exact .refl unchanged _
  split
  · change Layouts.Matches Row _ (d.body.map (TypeNames.coreRow _ _)).toList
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
    ∃ raw src, Site file rows raw ∧ HeaderAt text file rows raw.header ∧ coordinates d.header = coordinates raw.header ∧
      raw.body[i]? = some src ∧ At text file rows src ∧ coordinates ln = coordinates src ∧ ln.words = src.words := by
  obtain ⟨raw,source,_,opening,body⟩ := site.original
  obtain ⟨ln0,member,coords,words⟩ := body i ln hit
  obtain ⟨head,_,_,_,where_⟩ := source.positions doc
  have line_ : ln0 ∈ raw.body.toList := List.mem_of_getElem? (by simpa using member)
  exact ⟨raw,ln0,source,head,opening,member,(where_ _ line_).1,coords,words.explicit_ cmd⟩

end ViveProofs.CoreSyntax.File
