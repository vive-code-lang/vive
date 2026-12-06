-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Inputs

/-! Explicit local copies use the materialized boundary's price and
    bank policy, independently of unrelated candidates. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package

section
open Std.DHashMap.Internal

private theorem raw {m : Raw₀ String (fun _ => _root_.Unit)} (h : Raw.WFImp m.1) (f : String → Bool) (n : String) :
    (m.filter fun k _ => f k).contains n ↔ m.contains n ∧ f n := by
  rw [Raw₀.contains_eq_containsKey (Raw₀.wfImp_filter h),Raw₀.contains_eq_containsKey h,
    Std.Internal.List.containsKey_of_perm Raw₀.toListModel_filter]
  simp only [Std.Internal.List.containsKey_eq_true_iff_exists_mem,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨p,⟨m,accepted⟩,rfl⟩; exact ⟨⟨p,m,rfl⟩,accepted⟩
  · rintro ⟨⟨p,m,rfl⟩,accepted⟩; exact ⟨p,⟨m,accepted⟩,rfl⟩

theorem filtered (t : Std.HashSet String) (f : String → Bool) (n : String) :
    (t.filter f).contains n ↔ t.contains n ∧ f n :=
  raw (m := ⟨t.inner.inner.1, t.inner.inner.2.size_buckets_pos⟩) (Raw.WF.out t.inner.inner.2) f n

end

variable {l r : Placement} {o : RecipeOptions} {u : UnitReads} {root n : String}

def Copyable (l : Placement) (n : String) :=
  n ∈ l.boundaries ∧ (l.prices.getD n none).isSome ∧ l.convention.banked n = false

theorem copyable (h : Layout.Derived l p es trusted sums obj pub closed selection) :
    l.localCopies.get.contains n ↔ Copyable l n := by
  rw [h.localCopies,filtered]
  simp [Copyable,Std.HashSet.mem_iff_contains]

theorem Optimization.explicit (left : Layout.Derived l p es trusted sums obj pub closed sel)
    (right : Layout.Derived r q es' trust' sums' obj' pub' closed' sel')
    (old : l.localImports root) (new : r.localImports root)
    (cost : ∀ n, n ∈ u.bodies ∨ n ∈ u.boundaries → (Copyable l n ↔ Copyable r n))
    (sources : ∀ n, n ∈ u.bodies ∨ n ∈ u.boundaries →
      o.external l.workers.byName[root]!.decl.origin l.workers.byName[n]! =
        o.external r.workers.byName[root]!.decl.origin r.workers.byName[n]!)
    (entry : o.separate.contains root →
      (l.facts.read root).body.decl.nativeLeaf = (r.facts.read root).body.decl.nativeLeaf)
    (frames : o.optimize → FrameInputs l r o root u)
    (calls : o.inlineCalls → ∀ n ∈ u.bodies, substituted l o root n = substituted r o root n) : Optimization l r o root u := by
  by_cases on : o.optimize
  · refine ⟨?_,frames,fun _ => old.trans new.symm,fun n hit => ?_,?_,calls⟩
    · have hosts {x : Placement} (h : x.localImports root) : x.convention.hostOnly :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
      intro _
      funext contacts
      unfold Placement.sourceLinks
      rw [hosts old,hosts new]
      by_cases named : o.separate.contains root
      · rw [entry named]
      · simp [named]
    · simp only [WorkerRecipe.copies,Placement.copies,old,new,on,Bool.true_and,↓reduceIte]
      have same := Bool.eq_iff_iff.mpr ((copyable left).trans ((cost n hit).trans (copyable right).symm))
      rw [same,sources n hit]
    · simp [WorkerRecipe.examined,Placement.copies,old,new,on]
  · exact Optimization.plain (by simpa using on)

end ViveProofs.Packages.Receipts
