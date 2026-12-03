-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Diagnostics
import ViveProofs.Wire.Object

/-! An editor diagnostic selects its first covering or following token and exposes that range in the wire reply. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

open Lean Vive.Editor
open Vive.Surface (Token)
open Lean.Lsp (Range)

def fields (range : Range) (problem : Problem) : List (String × Json) :=
  [("range",toJson range),("severity",toJson 1),("source","vive"),("message",toJson problem.message)] ++
    problem.code.toList.map fun c => ("code",toJson c)

private theorem nodup (r : Range) (p : Problem) : ((fields r p).map Prod.fst).Nodup := by
  unfold fields
  cases p.code <;> simp

/-- The first token of this row whose end is strictly after the
    compiler's column. Whitespace can point at a following token. -/
inductive Selection (d : Document) (p : Problem) : Range → Prop where
  | token (i : Nat) (bound : i < (d.row p.line).size)
      (after_ : p.column < (d.row p.line)[i].column + (d.row p.line)[i].text.length)
      (first : ∀ j, (h : j < i) → (d.row p.line)[j].column + (d.row p.line)[j].text.length ≤ p.column) :
      Selection d p (d.span ((d.row p.line)[i],(d.row p.line)[i]))
  | point (past : ∀ t ∈ d.row p.line, t.column + t.text.length ≤ p.column) :
      Selection d p ⟨d.pos p.line p.column,d.pos p.line p.column⟩

private def picked (d : Document) (p : Problem) := (d.row p.line).find? fun t => t.column + t.text.length > p.column

private theorem token (found : picked d p = some t) : Selection d p (d.span (t,t)) := by
  obtain ⟨after_,i,bound,rfl,earlier⟩ := Array.find?_eq_some_iff_getElem.mp found
  refine .token i bound (by simpa using after_) ?_
  intro j h
  simpa using earlier j h

private theorem point (found : picked d p = none) : Selection d p ⟨d.pos p.line p.column,d.pos p.line p.column⟩ := by
  exact .point (by simpa [picked] using found)

theorem range (d : Document) (p : Problem) : ∃ r, Selection d p r ∧ p.report d = Json.mkObj (fields r p) := by
  unfold Problem.report
  change ∃ r, Selection d p r ∧ Json.mkObj (fields (((picked d p).map _).getD _) p) = Json.mkObj (fields r p)
  cases h : picked d p with
  | some t => exact ⟨_,token h,rfl⟩
  | none => exact ⟨_,point h,rfl⟩

structure Payload (d : Document) (p : Problem) (range : Range) (json : Json) : Prop where
  selected : Selection d p range
  area : json.getObjVal? "range" = .ok (toJson range)
  message : json.getObjVal? "message" = .ok (toJson p.message)
  severity : json.getObjVal? "severity" = .ok (toJson 1)
  source : json.getObjVal? "source" = .ok (toJson "vive")
  code : ∀ v, json.getObjVal? "code" = .ok v ↔ ∃ c, p.code = some c ∧ v = toJson c

/-- The individual fields of the actual JSON diagnostic. -/
theorem payload (d : Document) (p : Problem) : ∃ chosen, Payload d p chosen (p.report d) := by
  obtain ⟨r,sel,eq⟩ := range d p
  rw [eq]
  refine ⟨r,sel,?_,?_,?_,?_,?_⟩
  all_goals simp only [Wire.Object.field (nodup r p)]
  all_goals simp [fields,eq_comm]
  rfl

end ViveProofs.Diagnostics.Editor
