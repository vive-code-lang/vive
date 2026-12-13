-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Frame
import Vive.Core.Reference.Library.Collection.Decision.Protocol

/-! Once a run is selected, the narrowed interval always contains
    the predecessor of the upper bound, or index zero for an empty prefix. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol
open Vive.Core Reference Library Collection

namespace Search
def begin_ (r : Ring.Request) : Search := ⟨r,.initial r.ring,Scan.begin_ r.valid⟩
def advance (s : Search) (a : s.scan.active) (order : Nat) : Search :=
  ⟨s.toRequest,s.scan.next order,(Scan.Valid.step s.scan s.valid s.sound a order).1⟩
theorem smaller (s : Search) (a : s.scan.active) (order : Nat) :
    (s.advance a order).scan.budget < s.scan.budget :=
  (Scan.Valid.step s.scan s.valid s.sound a order).2
def final (s : Search) (key : Nat → Nat) : Search :=
  if a : s.scan.active then (s.advance a (key s.scan.logical)).final key else s
termination_by s.scan.budget
decreasing_by apply smaller
theorem complete (s : Search) (key) :
    ¬(s.final key).scan.active ∧ (s.final key).toRequest = s.toRequest := by
  rw [final];split
  · rename_i a; exact complete (s.advance a (key s.scan.logical)) key
  · rename_i no; exact ⟨no,rfl⟩
termination_by s.scan.budget
decreasing_by apply smaller
def answer (s : Search) := (s.scan.pos,s.scan.found)
def encloses (s : Search) (u : Nat) :=
  s.scan.back=0 ∧ s.scan.pos ≤ u-1 ∧ u-1 < s.scan.pos+s.scan.size

private theorem narrowing (s : Search) (a : s.scan.active) (h : s.encloses u)
    (more : s.scan.remaining ≠ 0) (side : s.scan.logical < u ↔ code ≤ 1) :
    (s.advance a code).encloses u := by
  have f := h.1
  have chosen := h.2
  have half : s.scan.size/2 ≠ 0 := by intro z; simp [Scan.remaining,f,z] at more
  simp only [Scan.logical,f,↓reduceIte] at side
  simp only [encloses,advance,Scan.next,f,↓reduceIte,Scan.trimPos _ s.sound.start]
  simp only [Scan.trim,Scan.skip,if_neg more,true_and]
  simp only [Scan.remaining,f,ne_eq,not_true_eq_false,half,↓reduceIte]
  split <;> omega

private theorem singleton (s : Search) (a : s.scan.active) (h : s.encloses u)
    (last : s.scan.remaining=0) (side : s.scan.logical<u ↔ key s.scan.logical ≤ 1) :
    (s.advance a (key s.scan.logical)).answer = Decision.result key u := by
  have f := h.1
  have chosen := h.2
  have n : s.scan.size=1 := by
    have width := last
    simp only [Scan.remaining,f,ne_eq,not_true_eq_false,↓reduceIte] at width
    split at width <;> omega
  have pos : s.scan.pos=u-1 := by omega
  have idx : s.scan.logical=u-1 := by simp [Scan.logical,f,n,pos]
  rw [idx] at side ⊢
  rw [←Decision.finalComparison side]
  simp only [answer,advance,Scan.next,f,↓reduceIte,Scan.trimPos _ s.sound.start]
  by_cases zero : key (u-1)=0 <;> simp [Scan.trim,Scan.skip,last,pos,zero]

theorem reaches (s : Search) (cut : Decision.Cut s.ring.len key u) (h : s.encloses u) :
    (s.final key).answer = Decision.result key u := by
  have a : s.scan.active := by unfold encloses at h; unfold Scan.active; omega
  have chosen := cut.side s.scan.logical (Scan.Valid.probe s.scan s.valid s.sound a).1
  rw [final,dif_pos a]
  by_cases last : s.scan.remaining=0
  · have done : ¬(s.advance a (key s.scan.logical)).scan.active := by
      simp [advance,Scan.active,Scan.next,h.1,Scan.trim,last]
    rw [final,dif_neg done]
    exact singleton s a h last chosen
  · exact reaches _ cut (narrowing s a h last chosen)
termination_by s.scan.budget
decreasing_by apply smaller
end Search

end ViveProofs.Libraries.Authored.DequeProtocol
