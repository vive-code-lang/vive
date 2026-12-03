-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Search.Split

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Search

variable {w : Window} {c : Request} {g : Layout p} (accepts : g.engine.Accepts w)
  (more : Smaller g pol w m (hi-lo)) (live : w.Valid xs) (in_ : Within lo hi c.rank) (limit : hi ≤ w.n)

private def prefixBank (w : Window) (xs : Storage) (c : Request) (lo hi stop : Nat) (b : Bank) :=
  (state w xs c lo hi 0 b).set 10 (reg stop)

include accepts more live in_ limit in
private theorem median (len : lo < stop ∧ stop < hi) (b : Bank) :
    PC g pol 17 m (prefixBank w xs c lo hi stop b) (post w xs c lo hi m) := by
  let k := (stop-lo)/2+lo
  have middle : Within lo stop k := ⟨by unfold k; omega,by unfold k; omega⟩
  let req : Request := ⟨lo,stop,k,0⟩
  have recurse := invoke g (c := req) (more req lo stop 0 xs live middle (by omega) (by decide) (by omega))
  obtain ⟨_,ok,_,_,ran,ys,rfl,rfl,valid,deny,ranked⟩ := recurse
  have changed : Edits lo hi (w.read xs) (w.read ys) := ranked.edits.extend (Nat.le_refl _) (Nat.le_of_lt len.2)
  have size := w.sized
  refine At.compute (g.body.site 17) 18 (Library.word_sub (Nat.le_of_lt len.1)) rfl ?_
  refine At.compute (g.body.site 18) 19 (half (j := stop-lo) (by omega)) rfl ?_
  refine At.compute (g.body.site 19) 17 (add ((stop-lo)/2) lo) rfl ?_
  refine At.call g.search (g.body.site 20) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 8)
    (restore_set (by simp) rfl) ?_
  cases ok with
  | false => exact refused g valid (deny rfl) changed rfl
  | true =>
    have inside : Within lo hi k := ⟨middle.1,Nat.lt_trans middle.2 len.2⟩
    apply before _ changed
    exact At.rebase (splitAt (last := stop) more valid in_ limit accepts inside) rfl

include accepts more live in_ limit in
theorem fallback (large : 16 < hi-lo) (b : Bank) :
    PC g pol 16 m (state w xs c lo hi 0 b) (post w xs c lo hi m) := by
  obtain ⟨_,_,_,_,ran,ys,stop,rfl,rfl,rfl,valid,deny,groups⟩ :=
    Gather.run (lo := lo) g.engine accepts g.grouping limit live (by omega)
  refine At.call g.gather (g.body.site 16) (fun s => (s.set 0 (w.root ys)).set 10 (stop.bind reg))
    ran rfl (by exact Nat.le_refl 7) (restore_pair (by simp) (by simp) rfl) ?_
  have changed := groups.edits (Nat.le_refl lo)
  cases stop with
  | none => exact refused g valid (deny rfl) changed rfl
  | some stop =>
    apply before _ changed
    exact At.rebase (median accepts more valid in_ limit (groups.smaller large)) rfl

end Search

end ViveProofs.Libraries.Resident
