-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Preserve
import ViveProofs.Effects.Api.Report
import ViveProofs.Json.Decode

/-! Changing the bound of a selected function is observable
    in the semantic document and API. When the surrounding
    signature and context agree, either document is identical
    exactly when the optional ordered effect names agree. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

def effects? (j : Lean.Json) (n : String) : Option (Array String) := do
  let fn ← definition? j n
  let field ← Json.field? fn "effects"
  (Lean.fromJson? field).toOption

private theorem decode (ts : Option (Array Token)) :
    (encoded ts).bind (fun j => (Lean.fromJson? j).toOption) = ts.map (·.map Token.text) := by
  cases ts <;> simp [encoded,Json.strings,Except.toOption]

theorem read_bound (shown : Field doc report n (Vive.Surface.Effects.annotation f)) :
    effects? doc n = bound f ∧ effects? report n = bound f := by
  obtain ⟨value,payload,result,row⟩ := shown.row
  simp [effects?,payload,result,row,decode,bound]

theorem identical_iff (env : Context i j false) (left : Selected i (some n) n f) (right : Selected j (some n) n g)
    (sig : Signature i.checked.types j.checked.types f g) (a : i.api (some n) = .ok first) (b : j.api (some n) = .ok second) :
    (i.contract (some n) = j.contract (some n) ↔ bound f = bound g) ∧ (first = second ↔ bound f = bound g) := by
  obtain ⟨x,from_,shown⟩ := effect_field a left
  obtain ⟨y,to_,shown'⟩ := effect_field b right
  have both := read_bound shown
  have after := read_bound shown'
  have equal (h : bound f = bound g) : Preserved i j (some n) := named env left right ⟨sig,h⟩
  constructor
  · refine ⟨?_,fun eq => (equal eq).payload⟩
    intro same
    have payload := Except.ok.inj (from_.symm.trans (same.trans to_))
    rw [←both.1,←after.1,payload]
  · constructor
    · intro same
      rw [←both.2,←after.2,same]
    · exact fun eq => Except.ok.inj (a.symm.trans ((equal eq).report.trans b))

end ViveProofs.Effects.Api.Edits
