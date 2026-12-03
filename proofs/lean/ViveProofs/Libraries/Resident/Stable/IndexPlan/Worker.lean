-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Passes

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace IndexPlan

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {w : Window} {a b : Indices} {width k : Nat}
  (g : Setup p q w a b) (small : width ≤ w.n)

variable (nonempty : 0 < w.n)

include g nonempty in
private theorem fill (i : Nat) (low : i ≤ w.n) (src : Indices) (same : a.Same src)
    (fixed : Fixed src.map i) (s : Bank) : PC p pol q 2 m (seed w src b i s) (result w a b m) := by
  have limit := Nat.lt_of_le_of_lt low w.sized
  refine At.lt (g.body.site 2) limit w.sized rfl rfl ?_ ?_
  · intro inside
    have pos : i < src.size := by rw [same.size]; exact Nat.lt_of_lt_of_le inside g.length_a
    let ys := src.write i i
    have remain : a.Same ys := same.trans ⟨rfl,Indices.size_write⟩
    have visit : Fixed ys.map (i+1) := by
      intro z lt
      by_cases eq : z = i
      · subst z; exact src.at_write pos limit
      · exact (src.kept (Ne.symm eq)).trans (fixed z (by omega))
    refine Indices.store (g.body.site 3) src (j := i) rfl rfl rfl pos limit ?_
    refine At.compute (g.body.site 4) 6 (inc i) rfl (At.jump (g.body.site 5) ?_)
    exact At.rebase (fill (i+1) inside ys remain visit) rfl
  · intro done
    have eq : i = w.n := by omega
    subst i
    refine At.write (g.body.site 6) 7 1 rfl ?_
    have keep : Matches a b src b := .inl ⟨same,.refl b⟩
    exact At.rebase (passes g 1 (by decide) nonempty src b keep (Runs.seed fixed 0 (Nat.zero_le _))) rfl
termination_by w.n-i

include g nonempty in
theorem worker : ∃ fuel ok src dst, Returns p pol fuel (Machine.frame q (args w a b)) m ok (args w src dst) m ∧
    Response w a b src dst ok := by
  have out : Produces p pol (Machine.frame q (args w a b)) m (result w a b m) := by
    refine Produces.start g.body (n := 13) (s := base w a b Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 12 w.n.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 6 0 rfl ?_
    exact At.rebase (fill g nonempty 0 (Nat.zero_le _) a (.refl a) (by intro _ h; omega)) rfl
  obtain ⟨cost,ok,_,_,ran,src,dst,rfl,rfl,post⟩ := out
  exact ⟨cost,ok,src,dst,ran,post⟩

end IndexPlan

end ViveProofs.Libraries.Resident.Stable
