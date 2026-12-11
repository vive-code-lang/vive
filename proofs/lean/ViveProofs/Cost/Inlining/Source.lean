-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Bounds
import ViveProofs.CoreSyntax.Body.Extension
import Vive.Surface.Program

/-! Surface compiler inputs discharge all structural hypotheses of the inline product theorem. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Surface.CallPlan (Mode)
open Retained (Frames)

def Ordered (rows : Std.HashMap String Std.Range) := ∀ (n : String) r, rows[n]? = some r → r.start ≤ r.stop

theorem Ordered.insert {rows : Std.HashMap String Std.Range} {r : Std.Range} (h : Ordered rows) (ok : r.start < r.stop) : Ordered (rows.insert key r) := by
  intro n x got
  rw [Std.HashMap.getElem?_insert] at got
  split at got
  · cases Option.some.inj got; exact Nat.le_of_lt ok
  exact h n x got

structure PreparedInput (i : Input) : Prop where
  indexed : Export.Indexed i.frameIndex
  ranges : Ordered i.entryChecks

/-- The union of selected source roots installs a matching physical
    index, and each skipped entry-check interval is ordered. -/
theorem inputs (h : Surface.Program.exportInputs p keys path = .ok i) : PreparedInput i := by
  unfold Surface.Program.exportInputs at h
  simp only [pure_bind] at h
  obtain ⟨_,_,afterRoots⟩ := Core.Result.bind_ok h
  obtain ⟨_,_,afterNames⟩ := Core.Result.bind_ok afterRoots
  split at afterNames
  -- The provider imports, when needed, are collected before the worker loop.
  case' isFalse => obtain ⟨_,_,afterNames⟩ := Core.Result.bind_ok afterNames
  all_goals
    obtain ⟨batch,rows,ready⟩ := Core.Result.bind_ok afterNames
    cases Except.ok.inj ready
    refine ⟨Export.input_indexed _,?_⟩
    -- The loop accumulates calls, declarations, entry checks, helpers and preamble.
    change Ordered batch.snd.snd.fst
    rw [←Array.forIn_toList] at rows
    apply CoreSyntax.Body.forIn_keeps (inv := fun r => Ordered r.snd.snd.fst) (by simp [Ordered]) ?_ rows
    intro f old keep tr compiled
    split at compiled
    · split at compiled
      · obtain ⟨group,_,issued⟩ := Core.Result.bind_ok compiled
        split at issued
        all_goals
          obtain ⟨_,_,saved⟩ := Core.Result.bind_ok issued
          cases Except.ok.inj saved
          first | exact keep | exact keep.insert (by assumption)
      cases Except.ok.inj compiled; exact keep
    cases Except.ok.inj compiled; exact keep

theorem input (h : Surface.Program.exportInput p key path = .ok i) : PreparedInput i := inputs h

/-- Inputs from the production Surface compiler meet all structural
    premises of the materialization bound, for every call mode. -/
theorem source_plan (built : Surface.Program.exportInputs p keys path = .ok i)
    (graph : buildGraph i = .ok g) (chosen : (choose g i.entry m).selected = .inline)
    (outcome : produce i m sym = .ok out) : ∃ parts, Bounds i g m sym parts out :=
  inline_product ((Export.prepares ..).mp graph) (inputs built).indexed (inputs built).ranges chosen outcome

/-- An inline request with no fallback report selects the inline plan. -/
theorem source_inline (built : Surface.Program.exportInput p key path = .ok i)
    (outcome : produce i .inline sym = .ok out) (preferred : out.selection = none) :
    ∃ g parts, Bounds i g .inline sym parts out := by
  obtain ⟨g,parts,prep,_,_,same⟩ := (product ..).mp outcome
  have picked : (choose g i.entry Mode.inline).selected = Mode.inline := by
    by_cases flag : (choose g i.entry Mode.inline).selected = Mode.inline
    · exact flag
    have yes : ((choose g i.entry .inline).report .inline g.source i.entry).isSome := (Export.reported ..).mpr (.inr flag)
    rw [same,image,(Export.rendered ..).2.2] at preferred
    rw [preferred] at yes
    contradiction
  obtain ⟨frames,bound⟩ := source_plan built ((Export.prepares ..).mpr prep) picked outcome
  exact ⟨g,frames,bound⟩

end ViveProofs.Cost.Inlining
