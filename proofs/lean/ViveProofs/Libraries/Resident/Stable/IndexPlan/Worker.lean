-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Passes

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace IndexPlan

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {policy : Bool} {w : IndexMerge.Reader policy} {a b : Indices} {P : Post} {width k : Nat}
  (g : Planner w p pol q m a b P) (small : width ≤ w.n)

variable (nonempty : 0 < w.n)

include g nonempty in
private theorem fill (i : Nat) (low : i ≤ w.n) (src : Indices) (same : a.Same src)
    (fixed : Fixed src.map i) (s : Bank) : PC w p pol q 1 m (seed w src b i s) P := by
  have more (lt : i < w.n) := fill (i+1) lt (src.write i i)
  have limit := Nat.lt_of_le_of_lt low w.sized
  cases policy <;> (
    refine At.lt (g.site 1) limit w.sized rfl rfl ?_ ?_
    · intro inside
      have pos : i < src.size := by rw [same.size]; exact Nat.lt_of_lt_of_le inside g.length_a
      let ys := src.write i i
      have remain : a.Same ys := same.trans ⟨rfl,Indices.size_write⟩
      have visit : Fixed ys.map (i+1) := by
        intro z lt
        by_cases eq : z = i
        · subst z; exact src.at_write pos limit
        · exact (src.kept (Ne.symm eq)).trans (fixed z (by omega))
      refine Indices.store (g.site 2) src (j := i) rfl rfl rfl pos limit ?_
      refine At.bin (g.site 3) (inc i) rfl (At.jump (g.site 4) ?_)
      exact At.rebase (more inside remain visit) rfl
    · intro done
      have eq : i = w.n := by omega
      subst i
      refine At.set (g.site 5) 1 rfl ?_
      have keep : Matches a b src b := .inl ⟨same,.refl b⟩
      exact At.rebase (passes g 1 (by decide) nonempty src b keep (Runs.seed fixed 0 (Nat.zero_le _))) rfl)
termination_by w.n-i

include g nonempty in
theorem plan (s : Bank) : PC w p pol q 0 m (base w a b s) P := by
  cases policy <;> (
    refine At.set (g.site 0) 0 rfl ?_
    exact At.rebase (fill g nonempty 0 (Nat.zero_le _) a (.refl a) (by intro _ h; omega)) rfl)

variable {v : Window}

theorem worker (g : Setup p q v a b) (nonempty : 0 < v.n) :
    ∃ fuel ok src dst, Returns p pol fuel (Machine.frame q (args v a b)) m ok (args v src dst) m ∧
      Response v a b src dst ok := by
  let w := Merge.reader v
  let engine : Planner w p pol q m a b (result v a b m) := {
    length_a := g.length_a, length_b := g.length_b
    target := g.target, body := g.body, cmp := g.merge.cmp, merge := g.merge.body
    reads := Merge.reads g.valid g.comparison
    done := by
      intro src dst pair order s
      exact At.finish (g.body.site 24) (args v src dst) rfl
        ⟨src,dst,rfl,rfl,pair,fun _ => order,by simp⟩
    refused := by
      intro src dst pair no s
      exact At.finish (g.body.site 25) (args v src dst) rfl
        ⟨src,dst,rfl,rfl,pair,by simp,fun _ => no⟩ }
  have out : Produces p pol (Machine.frame q (args v a b)) m (result v a b m) :=
    Produces.start g.body (plan engine nonempty Bank.empty) rfl
  obtain ⟨cost,ok,_,_,ran,src,dst,rfl,rfl,post⟩ := out
  exact ⟨cost,ok,src,dst,ran,post⟩

end IndexPlan

end ViveProofs.Libraries.Resident.Stable
