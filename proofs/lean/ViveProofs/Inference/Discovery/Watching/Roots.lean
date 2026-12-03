-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.UnificationProof

/-! A subscription follows the unresolved root of its original
    variable. Compression and allocation preserve old roots.
    Linking an unresolved class changes only its own status. -/

namespace ViveProofs.Inference.Discovery.Watching

open Vive.Surface Vive.Surface.Elaboration
open Unification

def root (f : Forest) (i : Var) := (f.find i).index
def typeAt (f : Forest) (i : Var) := (cell f.nodes (root f i)).type

def live (f : Forest) (i : Var) := if typeAt f i = none then some (root f i) else none

theorem type_iff (f : Forest) (i : Var) (ty : Ty) :
    typeAt f i = some ty ↔ ∀ σ, Fits f.nodes σ → σ i = ty := by
  have h := known_iff f i ty
  rw [(f.find i).trace.types] at h
  exact h

theorem live_iff (f : Forest) (i r : Var) : live f i = some r ↔ root f i = r ∧ typeAt f i = none := by
  unfold live
  split <;> simp_all

theorem live_none (f : Forest) (i : Var) : live f i = none ↔ typeAt f i ≠ none := by simp [live]

theorem fixed (f : Forest) (i : Var) : Fixed f.nodes (root f i) := (f.find i).trace.source.fixed

theorem root_bound (b : Bounded f.nodes) (h : v < f.nodes.size) : root f v < f.nodes.size :=
  b (f.find v).trace.source h

theorem of_fixed {f : Forest} (fix : Fixed f.nodes i) : root f i = i := (f.find i).trace.source.unique (.root fix)

theorem same {f g : Forest} (h : SamePaths f.nodes g.nodes) (i : Var) : root g i = root f i :=
  (g.find i).trace.source.unique (h (f.find i).trace.source)

theorem compressed (k : Found f j) (i : Var) : live k.forest i = live f i := by
  unfold live typeAt
  rw [same k.trace.same,k.trace.types]

theorem raised_live (f : Forest) (i v : Var) : live (f.raise i) v = live f v := by
  unfold live typeAt
  rw [same (raise_paths f i),raise_types]

theorem pushed {f : Forest} (b : Bounded f.nodes) (h : v < f.nodes.size) (ty : Option Ty) :
    live (f.push ty) v = live f v := by
  unfold live typeAt
  rw [same (push_paths f ty)]
  simp only [Forest.push,cell_push,if_neg (Nat.ne_of_gt (root_bound b h))]

private theorem root_link {f : Forest} (a : Fixed f.nodes i) (b : Fixed f.nodes j) (h : i < f.nodes.size) (v : Var) :
    root (f.link i j b) v = if root f v = i then j else root f v :=
  ((f.link i j b).find v).trace.source.unique (redirect_class a b h (f.find v).trace.source)

theorem linked {f : Forest} (a : Fixed f.nodes i) (b : Fixed f.nodes j) (h : i < f.nodes.size)
    (untyped : (cell f.nodes i).type = none) (v : Var) :
    live (f.link i j b) v = if live f v = some i then live f j else live f v := by
  unfold live typeAt
  rw [root_link a b h,of_fixed b]
  simp only [Forest.link,redirect_type]
  by_cases e : root f v = i
  · simp [e,untyped]
  · by_cases t : (cell f.nodes (root f v)).type = none <;> simp [e,t]

theorem own {f : Forest} (h : Fixed f.nodes r) : live f r = if (cell f.nodes r).type = none then some r else none := by
  simp only [live,typeAt,of_fixed h]

/-- A known type is forced in every assignment and persists as
    the set of assignments decreases. -/
theorem known_later {f g : Forest} (kept : ∀ σ, Fits g.nodes σ → Fits f.nodes σ) (hit : typeAt f i = some ty) :
    typeAt g i = some ty :=
  (type_iff ..).mpr fun σ m => (type_iff ..).mp hit σ (kept σ m)

end ViveProofs.Inference.Discovery.Watching
