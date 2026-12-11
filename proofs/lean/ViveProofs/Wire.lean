-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Binary64
import ViveProofs.Wire.Diagnostics
import ViveProofs.Wire.Observation

/-! S-TOOL-001 on the standalone driver's JSON values. `boundWords_iff` and
    `rejection_iff` characterize scalar inputs. `observed_iff` describes the
    output on a raw observation carrying a single word. -/

namespace ViveProofs.Wire
open Lean Vive.Surface Vive.Surface.Driver

theorem Arguments.at {i : Nat} (h : Arguments env ps vs ws) (p : ps[i]? = some (name, ty)) :
    ∃ v w, vs[i]? = some v ∧ ws[i]? = some w ∧ Binding env ty v w := by
  induction h generalizing i with
  | nil => contradiction
  | cons arg rest ih =>
    cases i with
    | zero =>
      cases p
      exact ⟨_,_,rfl,rfl,arg⟩
    | succ i => exact ih p

/-- When a run returns the transport word of a parameter of its result type,
    its public JSON value is exactly the input at that index. This covers every
    successful argument binding, including negative words and Boolean values. -/
theorem observed_argument {i : Nat} (bound : boundWords env fn args = .ok words)
    (param : fn.params[i]? = some (name, fn.result)) (word : words[i]? = some w)
    (raw : Observes obj w) :
    ∃ v, args[i]? = some v ∧ observed env fn.result obj = .ok (success v) := by
  obtain ⟨scalar, inputs⟩ := (boundWords_iff ..).mp bound
  obtain ⟨v,u,hv,hu,h⟩ := inputs.at (i := i) (ty := fn.result) (name := name) (by simpa using param)
  have eq : u = w := by simpa [word] using hu.symm
  subst u
  exact ⟨v, by simpa using hv, (observed_iff scalar raw).2 h⟩

/-- The scheduler's direct scalar result recovers the same input value. -/
theorem scalar_argument {i : Nat} (bound : boundWords env fn args = .ok words)
    (param : fn.params[i]? = some (name, fn.result)) (word : words[i]? = some w) :
    ∃ v, args[i]? = some v ∧ observeScalar env fn.result true [w.toNat] = .ok (success v) :=
  observed_argument bound param word (response_observes w)

end ViveProofs.Wire
