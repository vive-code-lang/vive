-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.InPlace.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace InPlace

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory}
  {width k : Nat} {data : Storage} (g : Layout p q) (cmp : Splice.Comparisons g.splice w)

variable (next : Sweep p pol q w m width (edge k (width+width) w.n)) (active : k+width < w.n)
  (valid : w.Valid data) (runs : RunsOf w data width k) (filled : PrefixOf w data (width+width) k)

include g cmp next active valid runs filled in
private theorem combine (s : Bank) : PC p pol q 9 m (atCall w data width k s) (result w data m) := by
  let hi := edge k (width+width) w.n
  obtain ⟨pair,tail⟩ := Series.pair runs active
  obtain ⟨_,ok,ys,ran,post⟩ := Splice.worker (pol := pol) (m := m) g.splice cmp _ _ _ data ⟨valid,pair,Edge.upper⟩
  have motion := post.motion.extend (Nat.zero_le _) Edge.upper
  refine At.call g.merge (g.body.site 9) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 7)
    (restore_set (by simp) rfl) ?_
  cases ok with
  | false => exact At.finish (g.body.site 17) (args w ys) rfl ⟨ys,rfl,rfl,.no post.valid motion (post.refused rfl)⟩
  | true =>
    have remains := Series.other tail post.motion.edits (Nat.le_refl _)
    have update := filled.extend (by omega) post.motion.edits (post.sorted rfl)
    refine At.write (g.body.site 10) 6 hi.toUInt64 rfl (At.jump (g.body.site 11) ?_)
    refine At.weaken (At.rebase (next ys post.valid remains update) rfl) ?_
    intro ok fields after end_
    obtain ⟨zs,out,mem,res⟩ := end_
    exact ⟨zs,out,mem,res.prior motion⟩

include g cmp next active valid runs filled in
theorem prepare (s : Bank) : PC p pol q 5 m (state w data width k s) (result w data m) := by
  let mid := k+width
  have limit := w.sized
  have le : mid ≤ w.n := Nat.le_of_lt active
  have count : mid + min (w.n-mid) width = edge k (width+width) w.n := by unfold mid edge; omega
  refine At.compute (g.body.site 5) 8 (add k width) rfl ?_
  refine At.compute (g.body.site 6) 7 (word_sub le) rfl ?_
  refine selectMin (g.body.site 7) (left := w.n-mid) (right := width) (by omega) (by omega) rfl rfl ?_
  refine At.compute (g.body.site 8) 10 ((add mid _).trans (congrArg Nat.toUInt64 count)) rfl ?_
  exact At.rebase (combine g cmp next active valid runs filled) rfl

end InPlace

end ViveProofs.Libraries.Resident.Stable
