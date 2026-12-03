-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Workers.Pivot
import ViveProofs.Libraries.Resident.Workers.PartitionAt
import ViveProofs.Libraries.IndexedSort.Workers.Partition

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Partition

open IndexedSort.Partition (midpoint)

def args (v : Window) (xs : Storage) (lo hi : Nat) (bounds : Option (Nat × Nat)) :=
  v.childArgs xs ++ #[reg lo,reg hi,bounds.bind fun lr => reg lr.1,bounds.bind fun lr => reg lr.2]

def SplitResult (v : Window) (lo hi : Nat) (xs ys : Storage) (b : Option (Nat × Nat)) :=
  v.Valid ys ∧ Edits lo hi (v.read xs) (v.read ys) ∧
    match b with
    | none => v.mayRefuse
    | some (l,r) => ∃ key, Split v.order key lo l r hi (v.read ys)

def result (v : Window) (lo hi : Nat) (xs : Storage) (m : Memory) : Post := fun ok out exit =>
  ∃ ys b, ok = b.isSome ∧ out = args v ys lo hi b ∧ exit = m ∧ SplitResult v lo hi xs ys b

def update (v : Window) (ys : Storage) (b : Option (Nat × Nat)) (l r : Nat) (s : Bank) :=
  ((s.set 0 (v.root ys)).set l (b.bind fun lr => reg lr.1)).set r (b.bind fun lr => reg lr.2)

theorem splitAt (h : PartitionAt.result v pos lo hi key xs m ok out exit) :
    ∃ ys b, ok = b.isSome ∧ out = PartitionAt.args v ys pos lo hi b ∧ exit = m ∧ SplitResult v lo hi xs ys b := by
  obtain ⟨ys,b,rfl,rfl,rfl,valid,edits,shape⟩ := h
  refine ⟨ys,b,rfl,rfl,rfl,valid,edits,?_⟩
  cases b with
  | none => exact shape
  | some pr => exact ⟨key,shape⟩

theorem run (g : Engine p) (accepts : g.Accepts v) (valid : v.Valid xs) (limit : hi ≤ v.n) (inside : lo < hi) :
    Produces p pol (Machine.frame g.partition.proc (args v xs lo hi none)) m (result v lo hi xs m) := by
  cases hi with
  | zero => omega
  | succ last =>
    let mid := midpoint lo (last+1)
    have size := v.sized
    have center : lo ≤ mid ∧ mid ≤ last := by dsimp [mid,midpoint]; omega
    have bound : last < v.n := by omega
    let body := g.partition_
    let start := ((v.child xs Bank.empty).set 4 (reg lo)).set 5 (reg (last+1))
    refine beginWorker body (n := 14) (s := start) ?_ (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
    refine At.write (body.site 0) 12 lo.toUInt64 rfl ?_
    refine At.write (body.site 1) 13 (last+1).toUInt64 rfl ?_
    refine At.compute (body.site 2) 9 (dec last) rfl ?_
    refine At.compute (body.site 3) 11 (Library.word_sub (Nat.le_of_lt inside)) rfl ?_
    refine At.compute (body.site 4) 10 (half (j := last+1-lo) (by omega)) rfl ?_
    refine At.compute (body.site 5) 10 (add lo ((last+1-lo)/2)) rfl ?_
    obtain ⟨_,_,_,_,ran,pos,rfl,rfl,rfl,median⟩ := Pivot.run (x := lo) (y := mid) g accepts valid bound (by omega) (by omega)
    refine At.call g.pivot (body.site 6) (·.set 8 (pos.bind reg)) ran rfl (by exact Nat.le_refl 8)
      (restore_set (by simp) rfl) ?_
    cases pos with
    | none =>
      exact At.finish (body.site 9) (args v xs lo (last+1) none) rfl ⟨xs,none,rfl,rfl,rfl,valid,.same,median⟩
    | some k =>
      have member := median.member
      have range : Within lo (last+1) k := ⟨by omega,by omega⟩
      obtain ⟨_,_,_,_,step,post⟩ := PartitionAt.run g accepts valid limit range
      obtain ⟨ys,b,rfl,rfl,rfl,done⟩ := splitAt post
      refine At.call g.partitionAt (body.site 7) (update v ys b 6 7) step rfl (by exact Nat.le_refl 9)
        (restore_three (by simp) (by simp) (by simp) rfl) ?_
      cases b with
      | none => exact At.finish (body.site 9) (args v ys lo (last+1) none) rfl ⟨ys,none,rfl,rfl,rfl,done⟩
      | some b => exact At.finish (body.site 8) (args v ys lo (last+1) (some b)) rfl ⟨ys,some b,rfl,rfl,rfl,done⟩

end Partition

end ViveProofs.Libraries.Resident
