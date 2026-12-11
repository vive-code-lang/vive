-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Syntax
import ViveProofs.Json.Object
import ViveProofs.Effects.Link.Distinct
import ViveProofs.Parser.Declarations.Sections

/-! A parsed outline reports one function row under the authored name.
    The body field carries the stored token pair with both coordinates. -/
namespace ViveProofs.Effects.Api.Edits.Outline
open Vive.Surface Authoring
open Lean (toJson)
open Json (field?)
open ViveProofs.Parser.Declarations (Distinct namesOf)

theorem token_text (t : Token) : field? (SyntaxJson.token t) "text" = some (toJson t.text) := by
  unfold SyntaxJson.token SyntaxJson.site
  simp only [Json.get_set (Json.object _), ↓reduceIte]

theorem coordinates (t : Token) :
    field? (SyntaxJson.token t) "line" = some (toJson t.line) ∧
      field? (SyntaxJson.token t) "column" = some (toJson t.column) := by
  unfold SyntaxJson.token SyntaxJson.site
  constructor <;> rw [Json.get_set (Json.object _),if_neg (by decide),Json.get] <;> rfl

def nameField (row : Lean.Json) := (field? row "name").bind (field? · "text")

private def render (d : Decl) (body : Option (Token × Token)) :=
  Lean.Json.mkObj [("name",SyntaxJson.token d.name), ("public",toJson d.isPublic),
    ("declaration",SyntaxJson.span d.span), ("body",(body.map SyntaxJson.span).getD .null)]

private theorem render_name : nameField (render d span) = some (toJson d.name.text) := by
  unfold nameField render
  rw [Json.get]
  exact token_text d.name

private theorem render_span : field? (render d (some (a,b))) "body" = some (SyntaxJson.span (a,b)) := by
  unfold render
  rw [Json.get]
  rfl

private theorem emitted (read : functionDecl d = some r) :
    nameField r = some (toJson d.name.text) ∧ d.name.text ∈ namesOf d := by
  cases eq : d.value <;> simp [functionDecl,eq,Id.run,pure,bind] at read
  all_goals
    subst r
    exact ⟨render_name, by simp [namesOf,Vive.Surface.Parser.entries,eq]⟩

def Listed (outline : Lean.Json) (name : String) (a b : Token) :=
  ∃ rows row, field? outline "functions" = some (.arr rows) ∧ row ∈ rows ∧
    nameField row = some (toJson name) ∧ field? row "body" = some (SyntaxJson.span (a,b)) ∧
      ∀ other ∈ rows, nameField other = some (toJson name) → other = row

theorem listed {m : ParsedModule} (distinct : Distinct m.declarations.toList) (mem : d ∈ m.declarations)
    (fn : d.value = .function f) (span : f.bodySpan = some (a,b)) : Listed (outline m) d.name.text a b := by
  have get : functionDecl d = some (render d (some (a,b))) := by unfold functionDecl; rw [fn,←span];rfl
  refine ⟨m.declarations.filterMap functionDecl,_,?_,Array.mem_filterMap.mpr ⟨d,mem,get⟩,render_name,render_span,?_⟩
  · unfold outline
    rw [Json.get]
    rfl
  intro row here name
  obtain ⟨e,member,hit⟩ := Array.mem_filterMap.mp here
  obtain ⟨word,claimed⟩ := emitted hit
  have same : e.name.text = d.name.text := Lean.Json.str.inj (Option.some.inj (word.symm.trans name))
  have owner := Link.distinct_owner namesOf _ (List.nodup_cons.mp distinct).2 (Array.mem_toList.mpr member)
    (Array.mem_toList.mpr mem) (same ▸ claimed) (emitted get).2
  subst e
  exact Option.some.inj (hit.symm.trans get)

end ViveProofs.Effects.Api.Edits.Outline
