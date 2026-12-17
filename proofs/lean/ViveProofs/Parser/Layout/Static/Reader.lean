-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Walk

/-! The production expansion agrees in both directions with the
    source trace, including all nested selections. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical (expandStatic)
open Vive.Surface.Frame.Logical.Static (expand boundInputs issuedNames)

private theorem present_iff (ts : Array Token) : ts.any (·.text == "static") ↔ HasStatic ts := by
  rw [←Array.any_toList]
  simp only [List.any_eq_true,beq_iff_eq,HasStatic]

private theorem run_iff (ts out : Array Token) :
    expand pending codes path ts = .ok out ↔ Expansion pending codes path ts out := by
  let input := boundInputs pending codes ts
  have prior : Earlier path input.2.size := by
    intro _ _ xs result shorter
    have : xs.size < ts.size := Nat.lt_of_lt_of_le shorter (boundInputs_bounds pending codes ts).1
    exact run_iff xs result
  rw [start]
  dsimp only
  by_cases active : HasStatic input.2
  · rw [if_pos ((present_iff input.2).mpr active),walk_iff prior]
    constructor
    · rintro ⟨xs,trace,eq⟩
      apply Expansion.run active
      rwa [eq]
    · intro sel
      cases sel with
      | raw quiet => exact False.elim (quiet active)
      | run _ trace => exact ⟨_,trace,rfl⟩
  · rw [if_neg (mt (present_iff input.2).mp active)]
    constructor
    · intro ok
      cases check : issuedNames input.1 codes path input.2 0 input.2.size with
      | error msg => rw [check] at ok; contradiction
      | ok _ =>
        rw [check] at ok
        cases Except.ok.inj ok
        exact .raw active check
    · intro sel
      cases sel with
      | raw _ check => rw [check]; rfl
      | run present _ => exact False.elim (active present)
termination_by ts.size

theorem expand_iff : expandStatic codes path ts = .ok out ↔ Expansion none codes path ts out := run_iff _ _

theorem Expansion.unique (a : Expansion pending codes path ts x) (b : Expansion pending codes path ts y) : x = y :=
  Except.ok.inj (((run_iff ts x).mpr a).symm.trans ((run_iff ts y).mpr b))

end ViveProofs.Parser.Layout.Static
