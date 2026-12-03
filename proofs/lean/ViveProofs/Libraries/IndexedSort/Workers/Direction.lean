-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Calls
import ViveProofs.Libraries.IndexedSort.Model.Insertion

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

def Order.flip (o : Order α) : Order α :=
  ⟨fun a b => o.le b a, o.refl, fun a b => o.trans b a⟩

theorem Sorted.step (h : Sorted o xs (j+1)) (next : o.le (xs j) (xs (j+1))) : Sorted o xs (j+2) := by
  intro a b le hi
  by_cases last : b = j+1
  · subst b
    by_cases same : a = j+1
    · subst a; exact o.refl _
    exact o.trans (h _ _ (by omega) (by omega)) next
  exact h a b le (by omega)

abbrev View.whole (v : View α) := v.base = 0 ∧ v.n = v.handle.length

variable {v : View α}

theorem View.first (h : v.whole) : (v.pos 1).toUInt64 = 1 := by simp [pos,h.1]
theorem View.zero (h : v.whole) : (v.pos 0).toUInt64 = 0 := by simp [pos,h.1]
theorem View.endpoint (h : v.whole) : (v.pos v.n).toUInt64 = v.handle.length.toUInt64 := by simp [pos,h.1,h.2]

namespace Direction

inductive Way where
  | ascending
  | descending
  | mixed

def code : Way → UInt64
  | .ascending => 0
  | .descending => 1
  | .mixed => 2

def Classified (o : Order α) (xs : Sequence α) (n : Nat) : Way → Prop
  | .ascending => Sorted o xs n
  | .descending => Sorted o.flip xs n
  | .mixed => True

def args (v : View α) (b : Option Way) : Slots := #[v.slot,reg (v.pos v.n),b.bind (word ∘ code)]

def result (v : View α) (before : Memory) : Post := fun ok out after =>
  ∃ b, ok = b.isSome ∧ out = args v b ∧ after = before ∧
    match b with
    | none => v.mayRefuse
    | some way => Classified v.order (v.read before) v.n way

def entry (v : View α) (b : Bank) := ((b.set 0 v.slot).set 1 (reg (v.pos v.n))).set 2 none

def state (v : View α) (i : Nat) (b : Bank) := ((entry v b).set 3 (reg (v.pos i))).set 5 none

abbrev PC (g : Kernel p q) (pol : RunPolicy) := At p pol g.h.direction.proc 7

variable {v : View α} {s : Bank} (g : Kernel p q) (a : Access p pol g.h v) (ready : v.ready m)

theorem refused (deny : v.mayRefuse) (same : Prefix (args v none) (packed 7 s)) :
    PC g pol 28 m s (result v m) := At.finish (g.direction.site 28) (args v none) same ⟨none,rfl,rfl,rfl,deny⟩

include a ready in
theorem ascending {j : Nat} (pos : j+1 ≤ v.n) (sort : Sorted v.order (v.read m) (j+1)) (b : Bank) :
    PC g pol 11 m (state v (j+1) b) (result v m) := by
  refine At.comparePos v (g.direction.site 11) pos (Nat.le_refl _) rfl rfl ?_ ?_
  · intro inside
    refine At.compute (g.direction.site 12) 4 (v.prior j) rfl ?_
    refine a.compare (g.direction.site 13) ready (i := j) (by omega) inside rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      refine At.compute (g.direction.site 14) 3 (v.after (j+1)) rfl ?_
      refine At.eq (g.direction.site 15) rank rfl ?_ ?_
      · intro _
        refine At.write (g.direction.site 26) 2 2 rfl ?_
        exact At.finish (g.direction.site 27) (args v (some .mixed)) rfl ⟨some .mixed,rfl,rfl,rfl,True.intro⟩
      · intro same
        refine At.drop (g.direction.site 10) rank rfl rfl ?_
        exact At.rebase (ascending inside (sort.step (cmp.left same))) rfl
    · exact fun deny => refused g deny rfl
  · intro stop
    have count : v.n = j+1 := by omega
    refine At.write (g.direction.site 22) 2 0 rfl ?_
    exact At.finish (g.direction.site 23) (args v (some .ascending)) rfl
      ⟨some .ascending,rfl,rfl,rfl,(show Sorted _ _ v.n from count.symm ▸ sort)⟩
termination_by v.n-j
decreasing_by omega

include a ready in
theorem descending {j : Nat} (pos : j+1 ≤ v.n) (sort : Sorted v.order.flip (v.read m) (j+1)) (b : Bank) :
    PC g pol 17 m (state v (j+1) b) (result v m) := by
  refine At.comparePos v (g.direction.site 17) pos (Nat.le_refl _) rfl rfl ?_ ?_
  · intro inside
    refine At.compute (g.direction.site 18) 4 (v.prior j) rfl ?_
    refine a.compare (g.direction.site 19) ready (i := j) (by omega) inside rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      refine At.compute (g.direction.site 20) 3 (v.after (j+1)) rfl ?_
      refine At.eq (g.direction.site 21) rank rfl ?_ ?_
      · intro _
        refine At.write (g.direction.site 26) 2 2 rfl ?_
        exact At.finish (g.direction.site 27) (args v (some .mixed)) rfl ⟨some .mixed,rfl,rfl,rfl,True.intro⟩
      · intro same
        refine At.drop (g.direction.site 16) rank rfl rfl ?_
        exact At.rebase (descending inside (sort.step (cmp.right same))) rfl
    · exact fun deny => refused g deny rfl
  · intro stop
    have count : v.n = j+1 := by omega
    refine At.write (g.direction.site 24) 2 1 rfl ?_
    exact At.finish (g.direction.site 25) (args v (some .descending)) rfl
      ⟨some .descending,rfl,rfl,rfl,(show Sorted _ _ v.n from count.symm ▸ sort)⟩
termination_by v.n-j
decreasing_by omega

include a ready in
private theorem undecided {j : Nat} (pos : j+1 ≤ v.n)
    (up : Sorted v.order (v.read m) (j+1)) (down : Sorted v.order.flip (v.read m) (j+1)) (b : Bank) :
    PC g pol 2 m (state v (j+1) b) (result v m) := by
  refine At.comparePos v (g.direction.site 2) pos (Nat.le_refl _) rfl rfl ?_ ?_
  · intro inside
    refine At.compute (g.direction.site 3) 4 (v.prior j) rfl ?_
    refine a.compare (g.direction.site 4) ready (i := j) (by omega) inside rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      refine At.compute (g.direction.site 5) 3 (v.after (j+1)) rfl ?_
      refine At.eq (g.direction.site 6) rank rfl ?_ ?_
      · intro same
        obtain ⟨low,high⟩ := cmp.equal same
        refine At.drop (g.direction.site 7) rank rfl rfl (At.jump (g.direction.site 8) ?_)
        exact At.rebase (undecided inside (up.step low) (down.step high)) rfl
      · intro _
        refine At.zero (g.direction.site 9) rank rfl ?_ ?_
        · intro lower
          refine At.drop (g.direction.site 10) rank rfl rfl ?_
          exact At.rebase (ascending g a ready inside (up.step (cmp.lower lower))) rfl
        · intro higher
          refine At.drop (g.direction.site 16) rank rfl rfl ?_
          exact At.rebase (descending g a ready inside (down.step (cmp.right higher))) rfl
    · exact fun deny => refused g deny rfl
  · intro stop
    have count : v.n = j+1 := by omega
    refine At.write (g.direction.site 22) 2 0 rfl ?_
    exact At.finish (g.direction.site 23) (args v (some .ascending)) rfl
      ⟨some .ascending,rfl,rfl,rfl,(show Sorted _ _ v.n from count.symm ▸ up)⟩
termination_by v.n-j
decreasing_by omega

include a ready in
theorem run (whole : v.whole) (nonempty : 1 ≤ v.n) :
    Produces p pol (Machine.frame g.h.direction.proc (args v none)) m (result v m) := by
  refine Produces.start g.direction (n := 7) (s := entry v Bank.empty) ?_ rfl
  refine At.write (g.direction.site 0) 6 (v.pos v.n).toUInt64 rfl ?_
  refine At.compute (g.direction.site 1) 3 (View.first whole).symm rfl ?_
  exact At.rebase (undecided g a ready (j := 0) nonempty .singleton .singleton) rfl

end Direction

end ViveProofs.Libraries.IndexedSort
