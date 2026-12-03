-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Kernel
import ViveProofs.Libraries.IndexedSort.Workers.Direction

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable.Direction

open IndexedSort.Direction (Way Classified)

def args (v : Window) (xs : Storage) (b : Option Way) : Slots :=
  #[v.slice xs,v.policyRef,reg v.n,b.bind (word ∘ IndexedSort.Direction.code)]

def result (v : Window) (xs : Storage) (m : Memory) : Post := fun ok out t =>
  ∃ b, ok = b.isSome ∧ out = args v xs b ∧ t = m ∧
    match b with
    | none => v.mayRefuse
    | some way => Classified v.order (v.read xs) v.n way

private def entry (v : Window) (xs : Storage) (b : Bank) :=
  (((b.set 0 (v.slice xs)).set 1 v.policyRef).set 2 (reg v.n)).set 3 none

private def state (v : Window) (xs : Storage) (i : Nat) (b : Bank) := ((entry v xs b).set 4 (reg i)).set 6 none

private abbrev PC (g : Layout p q) (pol : RunPolicy) := At p pol g.direction.proc 8

variable {v : Window} {s : Bank} (g : Layout p q) (a : g.engine.Accepts v) (ready : v.Valid xs)

private theorem refused (deny : v.mayRefuse) (same : Prefix (args v xs none) (packed 8 s)) :
    PC g pol 28 m s (result v xs m) := At.finish (g.direction_.site 28) (args v xs none) same ⟨none,rfl,rfl,rfl,deny⟩

include a in
private theorem compare (site : g.direction.proc.code[pc]? = some (.step (.call g.engine.child.shared.name [] [0,1,5,4,6] []) yes 28))
    (valid : v.Valid xs) (left : i < v.n) (right : j < v.n)
    (passed : ([0,1,5,4,6].map fun k => (packed 8 s)[k]!).toArray = v.sharedArgs xs i j none)
    (received : ∀ r : Option UInt64, ([0,1,5,4,6].map fun k =>
      (packed 8 (s.set 6 (r.map Value.word)))[k]!).toArray = v.sharedArgs xs i j r)
    (pass : ∀ r, Three v.order (v.read xs i) (v.read xs j) r → PC g pol yes m (s.put 6 r) P)
    (fail : v.mayRefuse → PC g pol 28 m (s.set 6 none) P) : PC g pol pc m s P := by
  obtain ⟨_,r,ran,post⟩ := g.engine.child.view_.compares a pol m xs valid i j left right
  apply At.call g.engine.child.shared site (fun s => s.set 6 (r.map Value.word)) ran passed (by exact Nat.le_refl 5)
    (restore_set (by simp) (received r))
  cases r with
  | none => exact fail post
  | some r => exact pass r post

include a ready in
private theorem ascending {j : Nat} (pos : j+1 ≤ v.n) (sort : Sorted v.order (v.read xs) (j+1)) (b : Bank) :
    PC g pol 11 m (state v xs (j+1) b) (result v xs m) := by
  refine At.lt (g.direction_.site 11) (Nat.lt_of_le_of_lt pos v.sized) v.sized rfl rfl ?_ ?_
  · intro inside
    refine At.compute (g.direction_.site 12) 5 (dec j) rfl ?_
    refine compare g a (g.direction_.site 13) ready (i := j) (by omega) inside rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      refine At.compute (g.direction_.site 14) 4 (inc (j+1)) rfl ?_
      refine At.eq (g.direction_.site 15) rank rfl ?_ ?_
      · intro _
        refine At.write (g.direction_.site 26) 3 2 rfl ?_
        exact At.finish (g.direction_.site 27) (args v xs (some .mixed)) rfl ⟨some .mixed,rfl,rfl,rfl,True.intro⟩
      · intro same
        refine At.drop (g.direction_.site 10) rank rfl rfl ?_
        exact At.rebase (ascending inside (sort.step (cmp.left same))) rfl
    · exact fun deny => refused g deny rfl
  · intro stop
    have count : v.n = j+1 := by omega
    refine At.write (g.direction_.site 22) 3 0 rfl ?_
    exact At.finish (g.direction_.site 23) (args v xs (some .ascending)) rfl
      ⟨some .ascending,rfl,rfl,rfl,(show Sorted _ _ v.n from count.symm ▸ sort)⟩
termination_by v.n-j
decreasing_by omega

include a ready in
private theorem descending {j : Nat} (pos : j+1 ≤ v.n) (sort : Sorted v.order.flip (v.read xs) (j+1)) (b : Bank) :
    PC g pol 17 m (state v xs (j+1) b) (result v xs m) := by
  refine At.lt (g.direction_.site 17) (Nat.lt_of_le_of_lt pos v.sized) v.sized rfl rfl ?_ ?_
  · intro inside
    refine At.compute (g.direction_.site 18) 5 (dec j) rfl ?_
    refine compare g a (g.direction_.site 19) ready (i := j) (by omega) inside rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      refine At.compute (g.direction_.site 20) 4 (inc (j+1)) rfl ?_
      refine At.eq (g.direction_.site 21) rank rfl ?_ ?_
      · intro _
        refine At.write (g.direction_.site 26) 3 2 rfl ?_
        exact At.finish (g.direction_.site 27) (args v xs (some .mixed)) rfl ⟨some .mixed,rfl,rfl,rfl,True.intro⟩
      · intro same
        refine At.drop (g.direction_.site 16) rank rfl rfl ?_
        exact At.rebase (descending inside (sort.step (cmp.right same))) rfl
    · exact fun deny => refused g deny rfl
  · intro stop
    have count : v.n = j+1 := by omega
    refine At.write (g.direction_.site 24) 3 1 rfl ?_
    exact At.finish (g.direction_.site 25) (args v xs (some .descending)) rfl
      ⟨some .descending,rfl,rfl,rfl,(show Sorted _ _ v.n from count.symm ▸ sort)⟩
termination_by v.n-j
decreasing_by omega

include a ready in
private theorem undecided {j : Nat} (pos : j+1 ≤ v.n)
    (up : Sorted v.order (v.read xs) (j+1)) (down : Sorted v.order.flip (v.read xs) (j+1)) (b : Bank) :
    PC g pol 2 m (state v xs (j+1) b) (result v xs m) := by
  refine At.lt (g.direction_.site 2) (Nat.lt_of_le_of_lt pos v.sized) v.sized rfl rfl ?_ ?_
  · intro inside
    refine At.compute (g.direction_.site 3) 5 (dec j) rfl ?_
    refine compare g a (g.direction_.site 4) ready (i := j) (by omega) inside rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      refine At.compute (g.direction_.site 5) 4 (inc (j+1)) rfl ?_
      refine At.eq (g.direction_.site 6) rank rfl ?_ ?_
      · intro same
        obtain ⟨low,high⟩ := cmp.equal same
        refine At.drop (g.direction_.site 7) rank rfl rfl (At.jump (g.direction_.site 8) ?_)
        exact At.rebase (undecided inside (up.step low) (down.step high)) rfl
      · intro _
        refine At.zero (g.direction_.site 9) rank rfl ?_ ?_
        · intro lower
          refine At.drop (g.direction_.site 10) rank rfl rfl ?_
          exact At.rebase (ascending g a ready inside (up.step (cmp.lower lower))) rfl
        · intro higher
          refine At.drop (g.direction_.site 16) rank rfl rfl ?_
          exact At.rebase (descending g a ready inside (down.step (cmp.right higher))) rfl
    · exact fun deny => refused g deny rfl
  · intro stop
    have count : v.n = j+1 := by omega
    refine At.write (g.direction_.site 22) 3 0 rfl ?_
    exact At.finish (g.direction_.site 23) (args v xs (some .ascending)) rfl
      ⟨some .ascending,rfl,rfl,rfl,(show Sorted _ _ v.n from count.symm ▸ up)⟩
termination_by v.n-j
decreasing_by omega

include a ready in
theorem run : Produces p pol (Machine.frame g.direction.proc (args v xs none)) m (result v xs m) := by
  refine Produces.start g.direction_ (n := 8) (s := entry v xs Bank.empty) ?_ rfl
  refine At.write (g.direction_.site 0) 7 v.n.toUInt64 rfl ?_
  refine At.write (g.direction_.site 1) 4 1 rfl ?_
  by_cases pos : 1 ≤ v.n
  · exact At.rebase (undecided g a ready (j := 0) pos .singleton .singleton) rfl
  refine At.lt (g.direction_.site 2) (i := 1) (by decide) v.sized rfl rfl (by omega) ?_
  intro _
  refine At.write (g.direction_.site 22) 3 0 rfl ?_
  exact At.finish (g.direction_.site 23) (args v xs (some .ascending)) rfl
    ⟨some .ascending,rfl,rfl,rfl,fun _ _ _ high => by omega⟩

end Unstable.Direction

end ViveProofs.Libraries.Resident
