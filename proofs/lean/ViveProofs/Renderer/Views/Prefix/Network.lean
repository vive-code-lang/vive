-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Prefix.Network
import Vive.Core.Optimize.Loops.Lanes.PrefixProof

/-! Compare the actual shuffle positions with a padded prefix.
    The second vector contributes the operator's identity. -/
namespace ViveProofs.Renderer.Views.Prefix
open Vive Core.IR Core.Loops.Lanes
open Core.Loops.Lanes.Prefix.Narrow
open C.Views.Prefix

theorem spin {s : Shuffles} (checked : s.ordered) (pad : α) (mix : α → α → α)
    (read : Nat → α) (stages : r ≤ s.stages.size) (j : Fin s.width) :
    s.spin pad mix read r j = Prefix.network pad mix read r j := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    have phase := (checked.2.1 ⟨r,stages⟩).2 j
    change s.route r j = some (if j.val < 2^r then s.width else j.val - 2^r) at phase
    simp only [Shuffles.spin, Prefix.network, phase, Option.getD_some]
    have hr : r ≤ s.stages.size := by omega
    rw [ih hr j]
    by_cases start : j.val < 2^r
    · simp [start]
    · have bound : j.val - 2^r < s.width := Nat.lt_of_le_of_lt (Nat.sub_le ..) j.isLt
      rw [if_neg start, if_neg start, if_pos bound, ih hr ⟨_,bound⟩]

variable {n : Network} {combine : Combine} {op : Bin}
variable (checked : n.ordered) (ident : n.pad = combine.identity)
variable (apply_ : n.op.eval = combine.eval)
variable (read : Nat → UInt64)

include checked ident apply_ in
theorem round (stages : r ≤ n.stages.size) (j : Fin n.width) :
    n.round read r j = roundLow n.layout combine read r j := by
  rw [Network.round, ident, apply_]
  exact spin checked _ _ _ stages j

def encode (op : Bin) (read : Nat → UInt64) (j : Nat) :=
  if op matches .sub then -read j else read j

include checked ident apply_ in
theorem lane (w : n.layout = .u8 ∨ n.layout = .u16le ∨ n.layout = .u32le ∨ n.layout = .u64le)
    (mode : Combine.forScan? op = some combine) (seed : UInt64) (j : Fin n.width) :
    n.lane (encode op read) seed j = orderedLow n.layout op read seed (j.val+1) := by
  have fit : j.val < 2^n.stages.size := checked.1 ▸ j.isLt
  rw [Network.lane,round checked ident apply_ _ (Nat.le_refl _) j,apply_]
  exact modularCarry n.layout w op mode read seed n.stages.size _ fit

theorem carried {n : Shuffles} (checked : n.ordered) (values : Nat → α) (j : Fin n.width) :
    n.carry values j = values (n.width - 1) := by
  simp [Shuffles.carry,checked.2.2,j.isLt]

end ViveProofs.Renderer.Views.Prefix
