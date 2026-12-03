-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Targets

/-! The post-expansion usage check accepts an unrequested
    declaration exactly when it is a public scheme. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Parser (Reads)

def Demanded (ts : Table) (pub : Visible) (log : List Occurrence) :=
  ∀ n ∈ ts, n ∈ pub ∨ ∃ c ∈ log, c.request.template.text = n

private def allowed (used pub : Visible) (pair : String × NumericTemplate) := pair.1 ∈ used ∨ pair.1 ∈ pub

private def accept (used pub : Visible) (pair : String × NumericTemplate) (_ : Unit) : Solve (ForInStep Unit) := do
  let (name,t) := pair
  unless used.contains name || pub.contains name do
    liftM <| failAt t.path t.binder.toSite "S_INFERENCE" "unused numeric template has no checked closed instance"
  return .yield ()

def checkUsed (ts : Table) (used pub : Visible) : Solve Unit := forIn ts () (accept used pub)

private theorem accept_iff (used pub pair) (q y z) :
    Reads (accept used pub pair ()) q y z ↔ allowed used pub pair ∧ y = .yield () ∧ z = q := by
  unfold accept allowed
  obtain ⟨n,t⟩ := pair
  simp only [Bool.or_eq_true, ← Std.HashSet.mem_iff_contains]
  split
  · simp [*, eq_comm]
  · rename_i no
    simp only [no, false_and, iff_false]
    intro bad
    cases bad

private theorem visit (used pub : Visible) (items : List (String × NumericTemplate)) (q z) :
    Reads (forIn items () (accept used pub)) q () z ↔ (∀ i ∈ items, allowed used pub i) ∧ z = q := by
  induction items with
  | nil => simp [eq_comm]
  | cons x xs ih =>
    rw [List.forIn_cons, ViveProofs.Parser.reads_bind]
    simp [accept_iff, ih, and_assoc, exists_and_left]

theorem used_iff (h : Links xs s) (ts : Table) (pub : Visible) (q z) :
    Reads (checkUsed ts s.instantiated pub) q () z ↔ Demanded ts pub xs ∧ z = q := by
  unfold checkUsed
  rw [Std.HashMap.forIn_eq_forIn_toList, visit]
  apply and_congr_left
  intro _
  constructor
  · intro good n mem
    have hit : ts[n]?.isSome := by simpa using mem
    obtain ⟨t, found⟩ := Option.isSome_iff_exists.mp hit
    have which := good (n,t) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found)
    simpa [allowed, h.needed, or_comm] using which
  · intro valid
    rintro ⟨n,t⟩ mem
    have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
    have has : ts[n]?.isSome := by simp [hit]
    simpa [allowed, h.needed, or_comm] using valid n (by simpa using has)

end ViveProofs.Inference.Templates
