-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Select.Frame

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Select

variable {w : Window} (g : Layout p q) (accepts : g.range.engine.Accepts w)
  (valid : w.Valid w.initial) (low : k < w.n)

include accepts valid low in
theorem endpoint (side : Side) (wanted : k = side.limit w.n) (s : Bank) :
    At p pol q 13 9 m ((state w k s).put 9 side.wanted) (post w k m) := by
  let body := g.body
  refine openSlice (body.site 9) valid rfl rfl rfl ?_
  obtain ⟨_,candidate,ran,edge⟩ := Endpoint.run g.edge accepts valid side (by omega)
  refine At.call g.extreme (body.site 10) (·.set 5 (candidate.bind reg)) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  cases candidate with
  | none =>
    refine dropSlice (body.site 20) w w.initial rfl ?_
    exact At.finish (body.site 21) (args w w.initial k) rfl
      ⟨w.initial,rfl,rfl,.inside low valid (fun _ => edge) (.refused .same)⟩
  | some j =>
    have within : j < w.n := edge.inside
    have chosen := Extreme.selected edge
    dsimp only at chosen
    rw [←wanted] at chosen
    refine dropSlice (body.site 11) w w.initial rfl ?_
    refine testEq (body.site 12) rfl rfl (Nat.lt_trans low w.sized) (Nat.lt_trans within w.sized) ?_ ?_
    · intro same
      have hold : swap (w.read w.initial) k j = w.read w.initial := by rw [same,swap_self]
      exact At.finish (body.site 19) (args w w.initial k) rfl
        ⟨w.initial,rfl,rfl,.inside low valid (by simp) (by rw [hold] at chosen; exact chosen)⟩
    · intro _
      refine g.range.engine.exchange (body.site 13) valid low within rfl (fun _ => rfl) ?_
      intro ys live changed
      exact At.finish (body.site 14) (args w ys k) rfl
        ⟨ys,rfl,rfl,.inside low live (by simp) (changed ▸ chosen)⟩

end Select

end ViveProofs.Libraries.Resident
