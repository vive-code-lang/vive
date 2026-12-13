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

def bound (ctx : Vive.Source.Headers.Context) (d : Vive.Source.Declaration) :=
  let resolve := fun n => ctx.types.getD n (ctx.owned.name d.header.number n)
  {d with header := Vive.Source.LocalNames.nameCodes resolve d.header}

def visible (s : Vive.Source.Headers.Scope) (d : Vive.Source.Declaration) :=
  if d.exported then s.codes else s.privateCases

private theorem bound_schema (ctx : Vive.Source.Headers.Context) (h : Schema d fields) :
    Schema (bound ctx d) fields := by
  refine ⟨?_,h.2⟩
  simp only [bound,Vive.Source.LocalNames.nameCodes]
  split
  · split <;> first | exact h.1 | rfl
  · exact h.1

private theorem bound_site (ctx : Vive.Source.Headers.Context) (d : Vive.Source.Declaration) (ws) :
    line (bound ctx d).header ws = line d.header ws := by
  simp only [bound,Vive.Source.LocalNames.nameCodes]
  split <;> (try split) <;> rfl

/-- Header collection retains the canonical family in its declared scope. -/
theorem collected (ctx : Vive.Source.Headers.Context) (h : Schema (filled d) layout) {j : Nat}
    (pos : layout[j]? = some (named k w f mask)) (col : Name k) (family : Name f)
    (ok : ctx.codes s d = .ok (next,decls)) :
    ∃ raw group, qualify d ctx.locate = .ok raw ∧
      let result := bound ctx raw
      declare (visible s result) result ctx.types.bindings = .ok (visible next result,group) ∧
        Dense group ∧ decls = #[result] := by
  unfold Vive.Source.Headers.Context.codes at ok
  obtain ⟨raw,normalized,ok⟩ := bind_ok ok
  obtain ⟨fields,schema,_⟩ := header h pos col family normalized
  obtain ⟨⟨codes,g⟩,seen,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨tables,_,ok⟩ := bind_ok ok
  obtain ⟨_,head_,finish⟩ := bind_ok ok
  obtain ⟨rfl,dense⟩ := (header_iff g (bound_schema ctx schema)).mp head_
  cases Except.ok.inj finish
  refine ⟨raw,g,normalized,?_,dense,rfl⟩
  change declare (visible s (bound ctx raw)) (bound ctx raw) ctx.types.bindings =
    .ok (visible (if (bound ctx raw).exported then {s with codes,tables} else
      {s with privateCases := codes, privateTables := tables}) (bound ctx raw),g)
  change declare (visible s (bound ctx raw)) (bound ctx raw) ctx.types.bindings = .ok (codes,g) at seen
  rw [seen]
  unfold visible
  cases (bound ctx raw).exported <;> rfl

/-- The emitted worker uses the resolved family name and the original source sites. -/
theorem emitted (ctx : Vive.Source.Headers.Context) (body : Vive.Source.Bodies.Context) {item : Vive.Source.Declaration}
    (h : Schema (filled d) layout) {j : Nat} (pos : layout[j]? = some (named k w f mask)) (col : Name k) (family : Name f)
    (read_ : ctx.codes s d = .ok (next,#[item]))
    (done_ : body.elaborate r state item = .ok out) :
    ∃ (ds : Array Vive.Source.Declaration) (t : Vive.Source.Declaration),
      out = state.append ds ∧ t ∈ ds.toList.tail ∧
      t.header = line d.header ["table",item.header.words[1]! ++ "_" ++ k,type_ w] ∧
      t.body.size = (expandMembers d.body).size-1 ∧ ∀ i src, (filled d).body[i+1]? = some src →
        ∃ n, MemberValue (body.codes.columnScope item) f mask src.words.tail[j]! n ∧ n < 2^w.bits ∧
          t.body[i]? = some (line src [toString n]) := by
  obtain ⟨raw,_,q,_,_,same⟩ := collected ctx h pos col family read_
  have eq : item = bound ctx raw := by simpa using congrArg Array.toList same
  obtain ⟨fields,schema,head_,width,present,origin⟩ := header h pos col family q
  have item_schema : Schema item (fields.map Prod.fst) := eq.symm ▸ bound_schema ctx schema
  have at_ : item.words.head? = some "codes" := by
    obtain ⟨xs,first⟩ := List.head?_eq_some_iff.mp item_schema.1
    unfold Vive.Source.Declaration.words
    rw [first]
    rfl
  simp only [Vive.Source.Bodies.Context.elaborate,at_,beq_self_eq_true,↓reduceIte] at done_
  obtain ⟨ds,ok,final_⟩ := bind_ok done_
  have rows : item.body = raw.body := by rw [eq]; rfl
  have site (ws) : line item.header ws = line d.header ws := by rw [eq,bound_site,head_,filled_site]
  rw [←rows] at origin width
  obtain ⟨t,mem,hdr,sz,cells⟩ := columnRows item_schema present col family origin ok
  exact ⟨ds,t,(Except.ok.inj final_).symm,mem,by rw [hdr,site],by rw [sz,width],cells⟩

end Scope

end ViveProofs.CodeColumns
