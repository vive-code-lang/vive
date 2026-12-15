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

/-- The defining file resolves the short name. Its provider can be private
    even when the importing file has a different family by that name. -/
theorem owned_family (owner : TypeNames) (bound : owner.bindings[short]? = some key)
    (raw : Thunk Vive.Source.Declaration) (codes : Vive.Surface.Frame.Codes) :
    owner.getD short short = key ∧
      ((CodeGroup.Attributes.source raw owner.bindings pending).scope codes).group? short =
        (codes.provider? key <|> codes.group? key) := by
  have present : ¬owner.bindings.isEmpty := by
    intro empty
    rw [Std.HashMap.getElem?_of_isEmpty empty] at bound
    contradiction
  have found : owner.bindings.getD short short = key := by
    rw [Std.HashMap.getD_eq_getD_getElem?,bound]
    rfl
  constructor
  · simp [TypeNames.getD,TypeNames.lookup?,bound]
  · simp [CodeGroup.Attributes.scope,Vive.Surface.Frame.Codes.inOwner,present,
      Vive.Surface.Frame.Codes.group?,found]

/-- Type sharing can rewrite the schema at its original site.
    It cannot add, remove or change any member row. -/
theorem grouped_rows (body : Array Line) :
    (annotate body).size = body.size ∧ ∀ i, (annotate body)[i]? = body[i]? ∨
      ∃ fields, i = 0 ∧ body[0]?.map (·.words) = some ("columns" :: fields) ∧
        (annotate body)[i]? = body[i]?.map (fun r =>
          {r with content := .text ("columns" :: typedFields (constants fields))}) := by
  unfold annotate
  split <;> try exact ⟨rfl,fun _ => Or.inl rfl⟩
  rename_i fields found
  dsimp only
  split <;> try exact ⟨rfl,fun _ => Or.inl rfl⟩
  refine ⟨by simp,fun i => ?_⟩
  by_cases first : i = 0
  · exact Or.inr ⟨fields,first,found,by simp [Array.getElem?_modify,first]⟩
  · exact Or.inl (by simp [Array.getElem?_modify,Ne.symm first])

def bound (ctx : Vive.Source.Headers.Context) (d : Vive.Source.Declaration) :=
  let resolve := fun n => ctx.catalogNames.codes.getD n n
  {d with header := Vive.Source.LocalNames.nameCodes resolve d.header,
          sourceName? := d.header.words[1]?}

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
      declare (visible s result) result ctx.catalogNames.codes = .ok (visible next result,group) ∧
        Dense group ∧ decls = #[result] := by
  unfold Vive.Source.Headers.Context.codes at ok
  obtain ⟨raw,normalized,ok⟩ := bind_ok ok
  obtain ⟨fields,schema,_⟩ := header h pos col family normalized
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨⟨codes,g⟩,seen,ok⟩ := bind_ok ok
  dsimp only at ok
  cases attr : g.attributes.isSome <;> simp only [attr, Bool.false_eq_true, ↓reduceIte, pure_bind] at ok
  case' true => obtain ⟨_,_,ok⟩ := bind_ok ok
  all_goals
    obtain ⟨_,head_,finish⟩ := bind_ok ok
    obtain ⟨rfl,dense⟩ := (header_iff g (bound_schema ctx schema)).mp head_
    cases Except.ok.inj finish
    refine ⟨raw,g,normalized,?_,dense,rfl⟩
    change declare (visible s (bound ctx raw)) (bound ctx raw) ctx.catalogNames.codes = .ok (codes,g) at seen
    rw [seen]
    cases exported : raw.exported <;> simp [visible,bound,exported]

/-- The emitted worker uses the resolved family name and the original source sites. -/
theorem emitted (ctx : Vive.Source.Headers.Context) (body : Vive.Source.Bodies.Context) {item : Vive.Source.Declaration}
    (h : Schema (filled d) layout) {j : Nat} (pos : layout[j]? = some (named k w f mask)) (col : Name k) (family : Name f)
    (read_ : ctx.codes s d = .ok (next,#[item]))
    (done_ : body.elaborate r state item = .ok out) :
    ∃ (ds : Array Vive.Source.Declaration) (t : Vive.Source.Declaration),
      out = state.append ds ∧ t ∈ ds.toList.tail ∧
      t.header = line d.header (tableWords item.exported ["table",item.header.words[1]! ++ "." ++ k,type_ w]) ∧
      t.body.size = (expandMembers d.body).size-1 ∧ ∀ i src, (filled d).body[i+1]? = some src →
        ∃ n, MemberValue (body.raw.codes.columnScope item) f mask src.words.tail[j]! n ∧ n < 2^w.bits ∧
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
