-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Model

/-! Consequences of the selected path for membership, free
    slots, capacity planning and publication. -/
namespace Vive.Core.Reference.Library.WordSet.Write
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

variable {r : Request K} {k : Path b}
theorem base (k : Path b) (x : Request K) : (source k x).Valid ∧ (source k x).items=x.t.items := by
  unfold source initial; split
  · exact ⟨valid _ _,items _ _⟩
  · exact ⟨x.valid,rfl⟩
theorem selected (h : validPath r k) (ready : k.ready) : (width b r).ok=k.issued := by
  cases b <;> cases k <;> first | contradiction | exact h.2 | exact h.2.1
theorem answer (h : validPath r k) (yes : k.issued) : (proposal b r).ok=k.ok := by
  cases b <;> cases k <;> first | contradiction | exact h.2.2
theorem changed (h : validPath r k) (no : k.ok=false) : (result k r).t=r.t := by
  cases b <;> cases k <;> first | contradiction | rfl | (rename_i c; cases c <;> first | contradiction | exact denied h.2.2)
theorem sized (k : Path b) (r : Request K) : (result k r).t.cap=(source k r).cap := by
  simp only [result]; split <;> simp
theorem held (k : Path b) (r : Request K) : (result k r).mem.held=r.mem.held+4*((result k r).t.cap-r.t.cap) := by
  rw [sized]
  by_cases yes : k.issued=true
  · simp only [result,source,initial,yes,↓reduceIte]
    have cap := Rehash.held (job b r)
    change (proposal b r).mem.held = if (proposal b r).ok then r.mem.held+4*(width b r).value-4*r.t.cap else r.mem.held at cap
    cases v : (proposal b r).ok
    · rw [denied v,cap]; simp [v]
    · rw [approved v,cap,if_pos v]; have := (limit_ b r).1; omega
  · simp [result,source,initial,yes]
theorem carries {k : Path false} (h : validPath r k) : decide (within r)=!k.carry := by
  cases k
  · exact decide_eq_false h
  · exact decide_eq_true h.1
  · exact decide_eq_true h.1
theorem contains {k : Path true} (h : validPath r k) : r.has=k.dup := by
  cases k <;> first | exact h | exact h.1 | exact h.1.1
theorem reusable {k : Path true} (h : validPath r k) (no : k.dup=false) : (r.t.holes≠[]) ↔ k.reuse := by
  cases k <;> simp_all [validPath,Path.reuse,Path.dup,wanted]
theorem exhausted {k : Path true} (h : validPath r k) (no : k.dup=false) (n : k.reuse=false) :
    (r.t.cap≤r.t.top) ↔ k.ready := by
  cases k <;> simp_all [validPath,Path.reuse,Path.dup,Path.ready,wanted]

structure Ready (r : Request K) (k : Path b) : Prop where
  avail : Supply.available (source k r)
  key : r.key∉(source k r).items
  holes : (source k r).holes≠[] ↔ k.reuse
  initial : k.issued=false → (source k r)=r.t
  at_ : k.reuse → k.issued=false
  miss : r.index=none

theorem open_ (h : validPath r k) (yes : k.adds) : Ready r k := by
  have e : b=true := by cases b <;> cases k <;> first | contradiction | rfl
  subst b
  have no : r.has=false := by rw [contains h]; cases k <;> first | contradiction | rfl
  have out : r.key∉r.t.items := of_decide_eq_false no
  have absent : r.index=none := by
    have ok := r.present.trans no; cases e : r.index
    · rfl
    · simp [e] at ok
  refine ⟨?_,by rw [(base k r).2]; exact out,?_,fun c => by simp [source,initial,c],?_,absent⟩
  · cases k with
    | hole => exact .inl h.2
    | space => exact .inr h.2.2
    | issue v =>
      have v' : v=true := yes
      exact .inr (enough h.2.1 (h.2.2.trans v')).2
    | _ => contradiction
  · cases k with
    | hole => exact iff_of_true h.2 rfl
    | space => exact iff_of_false (not_not_intro h.2.1) (by decide)
    | issue v =>
      have a : v=true := yes
      have g := (enough h.2.1 (h.2.2.trans a)).1
      exact iff_of_false (not_not_intro g) (by simp [Path.reuse])
    | _ => contradiction
  · cases k <;> simp [Path.reuse,Path.issued]

theorem consistent (h : validPath r k) : (result k r).t.Valid := by
  have v := (base k r).1
  unfold result; dsimp only
  split
  · rename_i y; exact Supply.valid v (open_ h y).avail (open_ h y).key
  · exact v

end Vive.Core.Reference.Library.WordSet.Write
