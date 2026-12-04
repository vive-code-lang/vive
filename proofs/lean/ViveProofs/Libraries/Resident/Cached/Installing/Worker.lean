-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Installing.Code

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Installing

open Stable (Indices)
open KeySort.Direction (Class)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {w : Window} {m : Memory} {idx : Indices}
  (g : Layout p q) (valid : w.Valid w.initial)

include g valid

private theorem mixed (enough : w.n ≤ idx.size) (plan : Stable.Plan w.n idx.map) :
    PC p pol q 6 m (state w (.mixed idx)) (result w (.mixed idx) m) := by
  obtain ⟨ys,out,ran,post⟩ := Stable.Apply.worker (pol := pol) (m := m) (id_ := idx.id_) g.step w.initial idx.table valid enough plan
  let a : Indices := ⟨idx.id_,out⟩
  have same : a.Same idx := ⟨rfl,post.preserved.size.symm⟩
  have release : Stable.Scratch.retire a m = (Plan.mixed idx).retire m := by
    unfold Plan.retire Plan.mixed Stable.Scratch.retire
    rw [same.size,same.id_]
  refine At.write (g.body.site 6) 6 w.n.toUInt64 rfl ?_
  refine At.call g.apply_ (g.body.site 7) (fun s => (s.set 0 (w.root ys)).set 5 a.slot) ran rfl
    (by exact Nat.le_refl 5) (restore_pair (by simp) (by simp) rfl) ?_
  refine Stable.Scratch.drop (g.body.site 8) a rfl ?_
  exact At.finish (g.body.site 9) (args w ys none) rfl ⟨ys,rfl,rfl,release,post.valid,post.moves,post.order⟩

private theorem direct (tag : Class) (light : tag ≠ .mixed) :
    PC p pol q 2 m (state w ⟨tag,idx⟩) (result w ⟨tag,idx⟩ m) := by
  refine Stable.Scratch.drop (g.body.site 2) idx rfl ?_
  refine At.zero (g.body.site 3) tag.word rfl ?_ ?_
  · intro zero
    have eq : tag = .forward := by cases tag <;> simp_all [Class.word]
    subst tag
    exact At.finish (g.body.site 9) (args w w.initial none) rfl ⟨w.initial,rfl,rfl,rfl,same valid⟩
  · intro nonzero
    have eq : tag = .reverse := by cases tag <;> simp_all [Class.word]
    subst tag
    refine Mirror.step (g.body.site 4) valid rfl rfl rfl ?_
    intro ys ok rev
    exact At.finish (g.body.site 5) (args w ys none) rfl ⟨ys,rfl,rfl,rfl,reversed ok rev⟩

theorem worker (pat : Plan) (room : pat.space w.n) (plan : Stable.Plan w.n (pat.index w.n)) :
    ∃ cost ys, Returns p pol cost (Machine.frame q (args w w.initial pat)) m true (args w ys none)
      (pat.retire m) ∧ placed w ys pat := by
  have out : Produces p pol (Machine.frame q (args w w.initial pat)) m (result w pat m) := by
    refine Produces.start g.body (n := 7) (s := start w pat) ?_ rfl
    refine At.advance (g.body.site 0) (t := state w pat) (ok := true) (after := m) rfl ?_
    obtain ⟨d,idx⟩ := pat
    refine At.eq (g.body.site 1) d.word rfl ?_ ?_
    · intro eq
      have match_ : d = .mixed := by cases d <;> simp_all [Class.word]
      subst d
      exact mixed g valid (room rfl) plan
    · intro no
      exact direct g valid d (fun e => no (by rw [e]; rfl))
  obtain ⟨_,_,_,_,ran,ys,rfl,rfl,rfl,post⟩ := out
  exact ⟨_,ys,ran,post⟩

end Installing

end ViveProofs.Libraries.Resident.Cached
