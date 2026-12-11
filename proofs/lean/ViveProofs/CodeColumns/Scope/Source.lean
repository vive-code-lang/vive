-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Scope.Projection
import Vive.Source.Headers
import Vive.Source.Bodies

namespace ViveProofs.CodeColumns

open Vive.Surface.Frame
open Vive.Surface (Token)

open Vive.Surface.Frame.CodeColumns
open Vive.Source (Declaration Line)
open Grammar.Lexical (Name)
open Vive.Core.Result (bind_ok)

namespace Scope

/-- A column read by an importer uses the public binding selected when the
    producer declared the family, even if the importer's short name differs. -/
theorem owned_family (owner : Vive.Source.LocalNames.OwnedTypes) (active : owner.start ≠ 0)
    (later : owner.start < number) (bound : owner.names[short]? = some key)
    (raw : Thunk Vive.Source.Declaration) (codes : Vive.Surface.Frame.Codes) :
    owner.name number short = key ∧
      ((Vive.Surface.Frame.CodeGroup.Attributes.source raw owner.names).scope codes).group? short = codes.group? key := by
  have present : ¬owner.names.isEmpty := by
    intro empty
    rw [Std.HashMap.getElem?_of_isEmpty empty] at bound
    contradiction
  have found : owner.names.getD short short = key := by
    rw [Std.HashMap.getD_eq_getD_getElem?,bound]
    rfl
  constructor
  · simp [Vive.Source.LocalNames.OwnedTypes.name,active,Nat.not_le_of_lt later,found]
  · simp [Vive.Surface.Frame.CodeGroup.Attributes.scope,Vive.Surface.Frame.Codes.inOwner,present,
      Vive.Surface.Frame.Codes.group?,found]

/-- A file's selection can only annotate the schema. Every other row and
    the schema's source location remain those of the authored table. -/
theorem selected_rows (types : ColumnTypes) (body : Array Line) :
    (types.annotate body).size = body.size ∧
    ∀ i, (types.annotate body)[i]? =
      if i = 0 ∧ (¬types.isEmpty ∨ body[0]?.any fun row =>
          row.words.head? == some "columns" && (constants row.words.tail).any (!·.1.contains ':')) then
        body[i]?.map (fun r => {r with content := .text (types.words r.words)})
      else body[i]? := by
  unfold ColumnTypes.annotate
  generalize (body[0]?.any fun row =>
    row.words.head? == some "columns" && (constants row.words.tail).any (!·.1.contains ':')) = grouped
  cases grouped <;> cases types.isEmpty <;> simp [Array.getElem?_modify,eq_comm]

/-- Successful header collection retains exactly the qualified declaration
    at a column family. Its dense row numbering was checked there. -/
theorem collected (ctx : Vive.Source.Headers.Context) (h : Schema (filled d) layout) {j : Nat}
    (pos : layout[j]? = some (named k w f mask)) (col : Name k) (family : Name f)
    (ok : ctx.codes s d = .ok (next,decls)) :
    ∃ result group, qualify d ctx.locate = .ok result ∧
      declare s.codes result ctx.owned.names = .ok (next.codes,group) ∧ Dense group ∧ decls = #[result] := by
  unfold Vive.Source.Headers.Context.codes at ok
  obtain ⟨result,normalized,ok⟩ := bind_ok ok
  obtain ⟨fields,schema,_⟩ := header h pos col family normalized
  obtain ⟨⟨codes,g⟩,seen,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,head_,finish⟩ := bind_ok ok
  obtain ⟨rfl,dense⟩ := (header_iff g schema).mp head_
  cases Except.ok.inj finish
  exact ⟨_,_,normalized,seen,dense,rfl⟩

/-- Header collection followed by body elaboration under its final
    visible code scope emits the exact table of member values. -/
theorem emitted (ctx : Vive.Source.Headers.Context) (body : Vive.Source.Bodies.Context) {item : Vive.Source.Declaration}
    (h : Schema (filled d) layout) {j : Nat} (pos : layout[j]? = some (named k w f mask)) (col : Name k) (family : Name f)
    (read_ : ctx.codes s d = .ok (next,#[item]))
    (done_ : body.elaborate r state item = .ok out) :
    ∃ (ds : Array Vive.Source.Declaration) (t : Vive.Source.Declaration),
      out = {state.append ds with blocks.shapes := state.blocks.shapes.declare item} ∧ t ∈ ds.toList.tail ∧
      t.header = line d.header ["table",d.header.words[1]! ++ "_" ++ k,type_ w] ∧
      t.body.size = (expandMembers d.body).size-1 ∧ ∀ i src, (filled d).body[i+1]? = some src →
        ∃ n, MemberValue (body.codes.columnScope item) f mask src.words.tail[j]! n ∧ n < 2^w.bits ∧
          t.body[i]? = some (line src [toString n]) := by
  obtain ⟨decl,_,q,_,_,same⟩ := collected ctx h pos col family read_
  have eq : item = decl := by simpa using congrArg Array.toList same
  subst decl
  obtain ⟨_,schema,_⟩ := header h pos col family q
  have at_ : item.words.head? = some "codes" := by
    obtain ⟨xs,head_⟩ := List.head?_eq_some_iff.mp schema.1
    unfold Vive.Source.Declaration.words
    rw [head_]
    rfl
  simp only [Vive.Source.Bodies.Context.elaborate,at_,beq_self_eq_true,↓reduceIte] at done_
  obtain ⟨ds,ok,final_⟩ := bind_ok done_
  obtain ⟨t,facts⟩ := table h pos col family q ok
  exact ⟨ds,t,(Except.ok.inj final_).symm,facts⟩

end Scope

end ViveProofs.CodeColumns
