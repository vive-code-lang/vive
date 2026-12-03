-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Walk

/-! The production expansion agrees in both directions with the
    source trace, including all nested selections. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical (expandStatic)
open Vive.Surface.Frame.Logical.Static (expand)

private theorem present_iff (ts : Array Token) : ts.any (·.text == "static") ↔ HasStatic ts := by
  rw [←Array.any_toList]
  simp only [List.any_eq_true,beq_iff_eq,HasStatic]

private theorem run_iff (ts out : Array Token) :
    expand codes path ts = .ok out ↔ Expansion codes path ts out := by
  have prior : Earlier codes path ts.size := by
    intro input result shorter
    exact run_iff input result
  rw [Vive.Surface.Frame.Logical.Static.expand.eq_1]
  by_cases active : HasStatic ts
  · rw [if_pos ((present_iff ts).mpr active),walk_iff prior]
    constructor
    · rintro ⟨xs,trace,eq⟩
      apply Expansion.run active
      rwa [eq]
    · intro sel
      cases sel with
      | raw quiet => exact False.elim (quiet active)
      | run _ trace => exact ⟨_,trace,rfl⟩
  · rw [if_neg (mt (present_iff ts).mp active),Except.ok.injEq]
    constructor
    · rintro rfl; exact .raw active
    · intro sel
      cases sel with
      | raw => rfl
      | run present _ => exact False.elim (active present)
termination_by ts.size

theorem expand_iff : expandStatic codes path ts = .ok out ↔ Expansion codes path ts out := run_iff _ _

theorem Expansion.unique (a : Expansion codes path ts x) (b : Expansion codes path ts y) : x = y :=
  Except.ok.inj ((expand_iff.mpr a).symm.trans (expand_iff.mpr b))

end ViveProofs.Parser.Layout.Static
