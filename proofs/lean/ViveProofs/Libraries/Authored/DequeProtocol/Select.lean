-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Loop

/-! An equal pivot after the wrap finishes immediately. Otherwise
    the selected run reaches the same last match or insertion point
    as the contiguous caller-driven search. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol
open Vive.Core Reference.Library.Collection

def pivot (r : Ring.Request) (key : Nat → Nat) := r.ring.second ≠ 0 ∧ key r.ring.first=1
instance : Decidable (pivot r key) := inferInstanceAs (Decidable (_ ∧ _))
def expected (r : Ring.Request) (key : Nat → Nat) (u : Nat) :=
  if pivot r key then (r.ring.first,true) else Decision.result key u

namespace Search
variable (r : Ring.Request)
private theorem wraps (h : r.ring.second≠0) : 0 < r.ring.first ∧ r.ring.first < r.ring.len := by
  unfold Ring.Data.second at h
  have head := r.valid.headed (i:=0) (by omega)
  unfold Ring.Data.first at *; omega

private theorem single (cut : Decision.Cut r.ring.len key u) (b : r.ring.second=0) :
    ((begin_ r).final key).answer = Decision.result key u := by
  have inside := cut.inside
  have n : r.ring.first=r.ring.len := by
    have low : r.ring.first ≤ r.ring.len := Nat.min_le_left ..
    unfold Ring.Data.second at b; omega
  by_cases z : r.ring.len=0
  · have empty : ¬(begin_ r).scan.active := by simp [begin_,Scan.initial,Scan.active,b,n,z]
    have end_ : u=0 := by omega
    rw [final,dif_neg empty,end_]
    simp [answer,begin_,Scan.initial,Scan.pos,Decision.result,Decision.hit]
  · apply reaches (begin_ r) cut
    simp only [encloses,begin_,Scan.initial,Scan.pos,b,n,Nat.sub_self,Nat.zero_add,true_and]
    omega

theorem selected (cut : Decision.Cut r.ring.len key u) :
    ((begin_ r).final key).answer = expected r key u := by
  by_cases b : r.ring.second=0
  · simpa [expected,pivot,b] using single r cut b
  obtain ⟨pos,inside⟩ := wraps r b
  have test := cut.side _ inside
  let s := begin_ r
  have a : s.scan.active := .inl b
  have idx : s.scan.logical=r.ring.first := by simp [s,begin_,Scan.logical,Scan.initial,b]
  let t := s.advance a (key r.ring.first)
  change (s.final key).answer = _
  rw [final,dif_pos a,idx]
  change (t.final key).answer = _
  by_cases eq : key r.ring.first=1
  · have done : ¬t.scan.active := by simp [t,advance,s,begin_,Scan.initial,Scan.next,b,eq,Scan.active]
    rw [final,dif_neg done]
    simp [t,answer,advance,s,begin_,Scan.initial,Scan.next,Scan.pos,b,eq,expected,pivot]
  · rw [expected,if_neg (show ¬pivot r key from fun h => eq h.2)]
    apply reaches t cut
    have bound := cut.inside
    by_cases before : key r.ring.first=0 <;>
      simp only [t,encloses,advance,s,begin_,Scan.initial,Scan.next,Scan.trim,Scan.pos,b,eq,before,
        Nat.reduceEqDiff,↓reduceIte,Nat.sub_self,Nat.add_zero,Nat.zero_add,true_and]
    · unfold Ring.Data.second;omega
    · omega

theorem partition (limit : u ≤ r.ring.len) (codes : ∀ i < r.ring.len, key i = if i < u then 0 else 2) :
    ((begin_ r).final key).answer = (u,false) := by
  have cut : Decision.Cut r.ring.len key u := ⟨limit,fun i lo => by rw [codes _ lo];split <;> omega⟩
  have no (i : Nat) (lo : i < r.ring.len) : key i ≠ 1 := by rw [codes _ lo];split <;> decide
  have first : ¬pivot r key := fun h => no _ (wraps r h.1).2 h.2
  have last : ¬Decision.hit key u := fun h => no _ (by have:=h.1;omega) h.2
  rw [selected r cut,expected,if_neg first,Decision.result,if_neg last]
end Search

end ViveProofs.Libraries.Authored.DequeProtocol
