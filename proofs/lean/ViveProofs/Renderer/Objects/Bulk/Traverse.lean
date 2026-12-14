-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Values
import ViveProofs.Renderer.Objects.Bulk.Path
import ViveProofs.Renderer.Objects.Bulk.Geometry

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable {p : Counter c g} {j : Job} {s : Slots} {base : Bases} {heap : Nat → Memory}

/-- The element body advances the byte prefix and only writes its scratch slots. -/
def Transfer (p : Counter c g) (j : Job) (base : Bases) (temps : List Nat) (s : Slots)
    (heap : Nat → Memory) :=
  ∀ k (t : Slots), k < j.count → Progress p j t (j.index k) → t[p.src]? = s[p.src]? → t.size = s.size →
    ∃ u, Path c base ⟨p.start,t,heap k⟩ ⟨p.inc,u,heap (k+1)⟩ ∧
      Progress p j u (j.index k) ∧ u[p.src]? = s[p.src]? ∧ u.size = s.size ∧ Outside temps t u

theorem Transfer.single (staged : p.Staged)
    (body : ∀ k (t : Slots), k < j.count → Progress p j t (j.index k) → t[p.src]? = s[p.src]? →
      ∃ d : Datum, Path c base ⟨p.start,t,heap k⟩ ⟨p.inc,t.set! p.temp (some d),heap (k+1)⟩) :
    Transfer p j base [p.temp] s heap := by
  intro k t hit pos src size
  obtain ⟨d,path⟩ := body k t hit pos src
  have kept : Outside [p.temp] t (t.set! p.temp (some d)) := by
    intro i hi
    have ne : p.temp ≠ i := Ne.symm (by simpa using hi)
    simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,pos.temp,ne]
  refine ⟨_,path,pos.read staged d,?_,by simpa using size,kept⟩
  exact (kept _ (by simpa using Ne.symm staged.1)).symm.trans src

theorem Transfer.laps (body : Transfer p j base temps s heap) (start : Progress p j s j.first)
    (k : Nat) (bounded : k ≤ j.count) :
    ∃ label t, Path c base ⟨g.header,s,heap 0⟩ ⟨label,t,heap k⟩ ∧
      Reaches c (.atom (g.branch p.start)) label ∧ Progress p j t (j.index k) ∧
      t[p.src]? = s[p.src]? ∧ t.size = s.size ∧ Outside (p.cursor :: temps) s t := by
  induction k with
  | zero =>
    rw [index_zero]
    exact ⟨_,_,⟨0,rfl⟩,.here p.first,start,rfl,rfl,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨label,t,steps,point,pos,src,size,kept⟩ := ih (by omega)
    have less := index_lt (show k < j.count by omega)
    have branch := walk (base := base) (m := heap k) point pos.branch
    rw [if_pos less] at branch
    obtain ⟨u,last,next,src,size,rest⟩ := body k t (by omega) pos src size
    let out := u.set! p.cursor (some (.number (j.index k+1)))
    have advance : Path c base ⟨p.inc,u,heap (k+1)⟩ ⟨p.back,out,heap (k+1)⟩ :=
      walk p.advance (next.advance less)
    have other (i : Nat) (ne : p.cursor ≠ i) : out[i]? = u[i]? := by
      simp [out,Array.set!_eq_setIfInBounds,Array.setIfInBounds,next.live,ne]
    refine ⟨_,out,steps.trans (Path.trans branch (last.trans advance)),p.again,?_,
      (other _ p.fresh.2.2.1).trans src,by simpa [out] using size,?_⟩
    · rw [index_succ]
      exact next.next _
    · intro i hi
      obtain ⟨ne,apart⟩ : i ≠ p.cursor ∧ i ∉ temps := by simpa using hi
      exact ((kept i hi).trans (rest i apart)).trans (other i (Ne.symm ne)).symm

/-- At the final branch only private scratch may differ from the shortcut. -/
theorem Transfer.finish (body : Transfer p j base temps s heap) (start : Progress p j s j.first)
    (zero : heap 0 = m) (end_ : j.index j.count = j.stop) :
    ∃ t, Path c base ⟨g.header,s,m⟩ ⟨g.finish,t,heap j.count⟩ ∧
      Outside temps (s.set! p.cursor (some (.number j.stop))) t := by
  obtain ⟨label,t,steps,point,pos,_,_,stable⟩ := body.laps start j.count (Nat.le_refl _)
  rw [zero] at steps
  rw [end_] at pos
  have final := walk (base := base) (m := heap j.count) point pos.branch
  rw [if_neg (show ¬j.stop < j.stop by simp [UInt64.lt_iff_toNat_lt])] at final
  refine ⟨t,steps.trans final,?_⟩
  intro i ht
  by_cases eq : i = p.cursor
  · subst i
    exact (start.next j.stop).cursor.trans pos.cursor.symm
  · simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds,start.live,Ne.symm eq] using stable i (by simp [eq,ht])

end ViveProofs.Renderer.Objects.Bulk
