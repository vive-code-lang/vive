-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Factory.Program

namespace Vive.C.Resources.Factory
def Gate.admits (g : Gate) := decide (g.first.toNat + g.count.toNat ≤ g.data.size)

theorem Gate.opened (g : Gate) (fit : g.data.size < 2^64) (addr : UInt64) :
    g.test addr = g.admits := by
  unfold test admits Objects.View.window
  have one : Nat.toUInt64 1 = 1 := rfl
  simp [one,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fit]
  split <;> simp_all [UInt64.toNat_sub,UInt64.toNat_ofNat_of_lt' fit] <;> omega

def Program.active : Program → Bool
  | .capacity _ => true
  | .pass test_ body => test_.all Gate.admits && body.active

def Program.representable : Program → Prop
  | .capacity f => 0 < f.width.toNat ∧ ∃ invoke, Container.Body.parse f.destructor = some ⟨f.symbol,.buffer,invoke⟩
  | .pass test_ body => (∀ g ∈ test_, g.data.size < 2^64) ∧ body.representable

def skipped : Growth.Completion := ⟨none,none,none⟩

theorem Program.estimate (body : Program) (links : body.representable)
    (grow : Growth.checked header) (rt : Header.Checked header) :
    body.eval header addr alloc count = some
      (if body.active then Growth.summary alloc count body.target.width else skipped) := by
  induction body with
  | capacity leaf =>
    obtain ⟨size,_,drop_⟩ := links
    exact Growth.complete grow rt drop_ size _
  | pass gate_ worker ih =>
    cases gate_ with
    | none => simpa [eval,target,active] using ih links.2
    | some g =>
      have same := g.opened (links.1 g rfl) addr
      cases ok : g.admits <;> simp [eval,target,active,skipped,same,ok,ih links.2]

end Vive.C.Resources.Factory
