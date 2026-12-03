-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Child
import ViveProofs.Libraries.Resident.Stable.Model.Order

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

/-- Stable sorting requires the tie code whenever both projected
    keys are equal. Code 2 then certifies strict descent. -/
def Reply (w : Window) (x y : Value) : Option UInt64 → Prop
  | none => w.mayRefuse
  | some code => Rank w.order x y code

def Exact (p : Checked) (q : CheckedProc) (w : Window) (fallible : Bool) :=
  ∀ pol m x y, w.allowed x → w.allowed y → ∃ fuel r,
    Returns p pol fuel (Machine.frame q (callback w.policy x y none)) m r.isSome (callback w.policy x y r) m ∧
      Reply w x y r ∧ (r = none → fallible = true)

theorem natural (a : Natural.CheckedOrder p q projection)
    (allowed : w.allowed = projection.Ready) (ordered : w.order = projection.order) : Exact p q w fallible := by
  intro pol m x y hx hy
  rw [allowed] at hx hy
  obtain ⟨n,r,done,answer⟩ := a.exact (policy := w.policy) (pol := pol) (m := m) hx hy
  exact ⟨n,some r,done,by unfold Reply; rw [ordered]; exact answer,by simp⟩

abbrev Arguments := Window → Storage → Nat → Nat → Option UInt64 → Slots

def Compares (args : Arguments) (p : Checked) (q : CheckedProc) (w : Window) :=
  ∀ pol m xs, w.Valid xs → ∀ i j, i < w.n → j < w.n → ∃ fuel r,
    Returns p pol fuel (Machine.frame q (args w xs i j none)) m r.isSome (args w xs i j r) m ∧
      Reply w (w.read xs i) (w.read xs j) r

theorem shared (g : Shared.Layout p q) (cmp : Exact p g.cmp.proc w g.fallible) :
    Compares Window.sharedArgs p q w := by
  intro pol m xs valid i j a b
  obtain ⟨_,r,ran,post,permit⟩ := cmp pol m _ _ (valid.members i a) (valid.members j b)
  obtain ⟨n,res⟩ := g.reply valid a b ran permit
  exact ⟨n,r,res,post⟩

theorem child (g : Child.Layout p q) (cmp : Exact p g.view_.cmp.proc w g.view_.fallible) :
    Compares Window.cmpArgs p q w := by
  intro pol m xs valid i j a b
  obtain ⟨_,r,ran,post⟩ := shared g.view_ cmp pol m xs valid i j a b
  obtain ⟨n,res⟩ := g.reply valid ran
  exact ⟨n,r,res,post⟩

end ViveProofs.Libraries.Resident.Stable
