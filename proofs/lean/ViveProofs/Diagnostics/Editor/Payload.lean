-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Diagnostics
import ViveProofs.Wire.Object

/-! A row diagnosis covers the authored row. Only a token diagnosis
    selects the first covering or following token. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Lean Vive.Editor
open Vive.Surface (Token)
open Lean.Lsp (Range)

def fields (range : Range) (problem : Problem) (links : List Json) : List (String × Json) :=
  [("range",toJson range),("severity",toJson 1),("source","vive"),("message",toJson problem.message)] ++
    (problem.code.toList.map fun c => ("code",toJson c)) ++ problem.context links

private theorem nodup (r : Range) (p : Problem) (links : List Json) : ((fields r p links).map Prod.fst).Nodup := by
  unfold fields Problem.context
  split <;> cases p.code <;> simp

inductive Selection (d : Document) (p : Problem) : Range → Prop where
  | row (missing : p.column = none) : Selection d p (d.rowRange p.line)
  | token (col : Nat) (known : p.column = some col) (i : Nat) (bound : i < (d.row p.line).size)
      (after_ : col < (d.row p.line)[i].column + (d.row p.line)[i].text.length)
      (first : ∀ j, (h : j < i) → (d.row p.line)[j].column + (d.row p.line)[j].text.length ≤ col) :
      Selection d p (d.span ((d.row p.line)[i],(d.row p.line)[i]))
  | point (col : Nat) (known : p.column = some col) (past : ∀ t ∈ d.row p.line, t.column + t.text.length ≤ col) :
      Selection d p ⟨d.pos p.line col,d.pos p.line col⟩

private def picked (d : Document) (p : Problem) (col : Nat) :=
  (d.row p.line).find? fun t => t.column + t.text.length > col

theorem range (d : Document) (p : Problem) (links : List Json) :
    ∃ r, Selection d p r ∧ p.report d links = Json.mkObj (fields r p links) := by
  refine ⟨p.range d,?_,rfl⟩
  unfold Problem.range
  cases h : p.column with
  | none => exact .row h
  | some col =>
    change Selection d p (((picked d p col).map (fun t => d.span (t,t))).getD ⟨d.pos p.line col,d.pos p.line col⟩)
    cases found : picked d p col with
    | some t =>
      obtain ⟨after_,i,bound,rfl,earlier⟩ := Array.find?_eq_some_iff_getElem.mp found
      refine .token col h i bound (by simpa using after_) ?_
      intro j hj
      simpa using earlier j hj
    | none => exact .point col h (by simpa [picked] using found)

structure Payload (d : Document) (p : Problem) (range : Range) (json : Json) : Prop where
  selected : Selection d p range
  area : json.getObjVal? "range" = .ok (toJson range)
  message : json.getObjVal? "message" = .ok (toJson p.message)
  severity : json.getObjVal? "severity" = .ok (toJson 1)
  source : json.getObjVal? "source" = .ok (toJson "vive")
  code : ∀ v, json.getObjVal? "code" = .ok v ↔ ∃ c, p.code = some c ∧ v = toJson c

/-- The individual fields of the actual JSON diagnostic. -/
theorem payload (d : Document) (p : Problem) (links : List Json := []) : ∃ chosen, Payload d p chosen (p.report d links) := by
  obtain ⟨r,sel,eq⟩ := range d p links
  rw [eq]
  refine ⟨r,sel,?_,?_,?_,?_,?_⟩
  all_goals simp only [Wire.Object.field (nodup r p links)]
  all_goals
    unfold fields Problem.context
    split <;> cases p.code <;> simp <;> rfl

theorem context (d : Document) (p : Problem) (links : List Json) (member : (k,v) ∈ p.context links) :
    (p.report d links).getObjVal? k = .ok v := by
  obtain ⟨r,_,eq⟩ := range d p links
  rw [eq,Wire.Object.field (nodup r p links)]
  exact List.mem_append_right _ member

end ViveProofs.Diagnostics.Editor
