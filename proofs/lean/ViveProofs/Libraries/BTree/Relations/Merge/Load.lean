-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Merge.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Merge

open Resident.Stable.Scratch (retire)

theorem wanted (site : q.code[pc]? = some (.step (.cmp .eq x (.lit 1)) y z)) (w : Bool)
    (read_ : readArg (packed n s) x = .ok (number w))
    (yes : w = true → At p pol q n y m s P) (no : w = false → At p pol q n z m s P) : At p pol q n pc m s P := by
  cases w
  · exact At.eq site 0 read_ (by intro bad;contradiction) (fun _ => no rfl)
  · exact At.eq site 1 read_ (fun _ => yes rfl) (fun h => (h rfl).elim)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {t : Trees} {w : Bool} {i j : Nat} {a b : Tape}

theorem left (g : Layout p q t.a.projection) (go : Need p q pol m t w i j) : Entry p q pol m t w i j := by
  intro a b ca cb s
  by_cases done_ : t.a.n ≤ i
  · obtain ⟨_,end_⟩ := Read.finished (m:=m) (pol:=pol) g.read_Job ca done_
    refine At.call g.read_ (g.body.site 3) (·.set 6 none) end_ rfl (restore_set rfl) ?_
    refine At.set (g.body.site 4) 1 rfl ?_
    exact At.rebase (finish (g.body.site 5) (g.body.site 6) (g.body.site 7) (yes:=true)
      ⟨fun _ => Trees.empty done_,fun _ => rfl⟩ i j) rfl
  have lt := Nat.lt_of_not_ge done_
  obtain ⟨_,u,read_,next_,same⟩ := Read.worker (pol:=pol) (m:=m) g.read_Job ca lt
  let val := path t.a (i+1) u
  refine At.call g.read_ (g.body.site 3) (fun x => (x.set 4 (some val)).set 6 (ref (t.a.key i))) read_ rfl
    (restore_pair rfl) ?_
  refine At.weaken (At.rebase (go u b next_ cb) rfl) ?_
  exact fun _ _ _ => transport Iff.rfl same (.refl _)

theorem right (g : Layout p q t.a.projection) (go : Compare p q pol m t w i j) : Need p q pol m t w i j := by
  intro a b ca cb s
  by_cases done_ : t.b.n ≤ j
  · obtain ⟨_,end_⟩ := Read.finished (m:=m) (pol:=pol) g.read_Job cb done_
    refine At.call g.read_ (g.body.site 8) (·.set 7 none) end_ rfl (restore_set rfl) ?_
    have yes : t.holds w i j ↔ w = false := Trees.noRight ca.bound done_
    refine At.clear (g.body.site 34) 6 rfl ?_
    refine At.write (g.body.site 27) 9 (number (!w)) (by cases w <;> rfl) ?_
    refine At.set (g.body.site 28) (number (!w)) rfl ?_
    have res : answer (t.holds w i j) (!w) := by simp [answer,yes]
    exact At.rebase (finish (g.body.site 29) (g.body.site 30) (g.body.site 31) res (i+1) j) rfl
  have lt := Nat.lt_of_not_ge done_
  obtain ⟨_,v,read_,next_,same⟩ := Read.worker (pol:=pol) (m:=m) g.read_Job cb lt
  let val := path t.b (j+1) v
  refine At.call g.read_ (g.body.site 8) (fun x => (x.set 5 (some val)).set 7 (ref (t.b.key j))) read_ rfl
    (restore_pair rfl) ?_
  refine At.weaken (At.rebase (go a v ca next_) rfl) ?_
  exact fun _ _ _ => transport Iff.rfl (.refl _) same

end Merge

end Relations

end ViveProofs.Libraries.BTree
