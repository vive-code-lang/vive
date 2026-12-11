-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.PositionViews
import Vive.Core.Result

namespace Vive.Core.Check

/-- Each boundary can have a different position on the same descriptor. -/
structure ViewHolders where
  entry : Option Slot := none
  success : Option Slot := none
  refusal : Option Slot := none

abbrev MutablePositions := Std.HashMap String ViewHolders

namespace MutablePositions

private def claim (old : Option Slot) (live : Bool) (s : Slot) (src when_ : String) : Result (Option Slot) :=
  if live then
    match old with
    | some other => .error s!"simultaneously live mutable positions '{other.name}' and '{s.name}' share '{src}' {when_}"
    | none => .ok (some s)
  else .ok old

def add (seen : MutablePositions) (src : String) (s : Slot) (yes no : Bool) : Result MutablePositions := do
  let old := seen[src]?.getD {}
  let entry ← claim old.entry s.live s src "at entry"
  let success ← claim old.success yes s src "on success"
  let refusal ← claim old.refusal no s src "on refusal"
  return seen.insert src {entry,success,refusal}

/-- At every boundary where the position is live, it holds its descriptor. -/
def Registered (seen : MutablePositions) (views : PositionViews) (src : String) (s : Slot) : Prop :=
  let owner := seen[src]?.getD {}
  (s.live → owner.entry = some s) ∧
  (views.yes s.name → owner.success = some s) ∧
  (views.no s.name → owner.refusal = some s)

private theorem claim_keeps (step : claim old live s src phase = .ok next) :
    (∀ t, old = some t → next = some t) ∧ (live → next = some s) := by
  cases live <;> cases old <;> simp_all [claim]

theorem registers {views : PositionViews} (ok : add seen view t (views.yes t.name) (views.no t.name) = .ok after)
    (had : Registered seen views src s ∨ view = src ∧ t = s) : Registered after views src s := by
  unfold add at ok
  obtain ⟨_,e,ok⟩ := Result.bind_ok ok
  obtain ⟨_,y,ok⟩ := Result.bind_ok ok
  obtain ⟨_,n,ok⟩ := Result.bind_ok ok
  cases ok
  unfold Registered
  rw [Std.HashMap.getElem?_insert]
  by_cases eq : view = src
  · subst view
    simp only [beq_self_eq_true,↓reduceIte,Option.getD_some]
    rcases had with old | ⟨_,rfl⟩
    · exact ⟨fun live => (claim_keeps e).1 _ (old.1 live),
        fun live => (claim_keeps y).1 _ (old.2.1 live), fun live => (claim_keeps n).1 _ (old.2.2 live)⟩
    · exact ⟨(claim_keeps e).2,(claim_keeps y).2,(claim_keeps n).2⟩
  simpa [eq] using had.resolve_right (fun h => eq h.1)

theorem Registered.exclusive (left : Registered seen views src a) (right : Registered seen views src b) (ne : a ≠ b) :
    ((a.live && b.live) || (views.yes a.name && views.yes b.name) ||
      (views.no a.name && views.no b.name)) = false := by
  apply Bool.eq_false_iff.mpr
  intro both
  simp only [Bool.or_eq_true,Bool.and_eq_true] at both
  rcases both with ((⟨x,y⟩ | ⟨x,y⟩) | ⟨x,y⟩)
  · exact ne (Option.some.inj ((left.1 x).symm.trans (right.1 y)))
  · exact ne (Option.some.inj ((left.2.1 x).symm.trans (right.2.1 y)))
  · exact ne (Option.some.inj ((left.2.2 x).symm.trans (right.2.2 y)))

end MutablePositions
end Vive.Core.Check
