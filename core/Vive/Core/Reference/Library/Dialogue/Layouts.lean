-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Publication

/-! Construct short provider reply layouts from per-argument observations. The functions handling a word or one descriptor have at most four ABI positions. -/
namespace Vive.Core.Reference.Library.Dialogue

theorem Layout.one {a0 : Output} {args slots : Slots}
    (h0 : a0.matches args slots[0]!) :
    Layout.holds #[a0] args slots := by
  intro i lt
  change i < 1 at lt
  rcases (show i = 0 by omega) with rfl
  · exact h0

theorem Layout.two {a0 a1 : Output} {args slots : Slots}
    (h0 : a0.matches args slots[0]!) (h1 : a1.matches args slots[1]!) :
    Layout.holds #[a0,a1] args slots := by
  intro i lt
  change i < 2 at lt
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact h0
  · exact h1

theorem Layout.three {a0 a1 a2 : Output} {args slots : Slots}
    (h0 : a0.matches args slots[0]!) (h1 : a1.matches args slots[1]!) (h2 : a2.matches args slots[2]!) :
    Layout.holds #[a0,a1,a2] args slots := by
  intro i lt
  change i < 3 at lt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

theorem Layout.four {a0 a1 a2 a3 : Output} {args slots : Slots}
    (h0 : a0.matches args slots[0]!) (h1 : a1.matches args slots[1]!) (h2 : a2.matches args slots[2]!) (h3 : a3.matches args slots[3]!) :
    Layout.holds #[a0,a1,a2,a3] args slots := by
  intro i lt
  change i < 4 at lt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Vive.Core.Reference.Library.Dialogue
