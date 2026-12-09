-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Prefix.Lap
import Vive.C.Views.Worker.Delivery

/-! The dispatcher writes the cursor and carrier only. The next
    ordinary sample and update overwrite the two private objects
    that the scalar traversal would have written along the way. -/
namespace ViveProofs.Renderer.Views.Prefix
open Vive C.Views C.Views.Prefix
open Paint (slot)
variable {w : Worker} {p : Plan} {a : Shape w p} {s t u : Slots}

structure ExceptAt (keys : List Nat) (s t : Slots) : Prop where
  size : s.size = t.size
  other : ∀ j, j ∉ keys → s[j]? = t[j]?

def marks (a : Shape w p) := [a.fields.cursor,a.fields.state,a.fields.sample,a.fields.work]
def scratch (a : Shape w p) := [a.fields.sample,a.fields.work]

theorem ExceptAt.refl : ExceptAt keys s s := ⟨rfl,fun _ _ => rfl⟩
theorem ExceptAt.trans (x : ExceptAt keys s t) (y : ExceptAt keys t u) : ExceptAt keys s u :=
  ⟨x.size.trans y.size,fun j h => (x.other j h).trans (y.other j h)⟩
theorem ExceptAt.edit (m : i ∈ keys) : ExceptAt keys (slot s i v) s := by
  refine ⟨by simp [slot],?_⟩
  intro j outside
  have diff : i ≠ j := fun e => outside (e ▸ m)
  simp [slot,diff]

theorem writes (a : Shape w p) (s i z x) : ExceptAt (marks a) (advance a s i z x) s := by
  unfold advance kept
  apply ExceptAt.trans (ExceptAt.edit (by simp [marks]))
  apply ExceptAt.trans (ExceptAt.edit (by simp [marks]))
  split
  · exact .edit (by simp [marks])
  · exact ExceptAt.trans (ExceptAt.edit (by simp [marks])) (ExceptAt.edit (by simp [marks]))

abbrev saved (a : Shape w p) (s : Slots) (idx state : UInt64) := slot (slot s a.fields.cursor idx) a.fields.state state

theorem ExceptAt.published (h : ExceptAt (marks a) t s) (active : At a t d hi i z) :
    ExceptAt (scratch a) t (saved a s i z) := by
  have saved_ : saved a t i z = t := by simp [Prefix.saved,Paint.retain active.cursor,Paint.retain active.carry]
  rw [←saved_]
  refine ⟨by simp [Prefix.saved,slot,h.size],?_⟩
  intro j outside
  by_cases st : a.fields.state = j
  · subst j; simp [Prefix.saved,slot,Paint.bound active.carry,←h.size]
  by_cases cur : a.fields.cursor = j
  · subst j; simp [Prefix.saved,slot,st,Paint.bound active.cursor,←h.size]
  have before := h.other j (by simp_all [marks,scratch,Ne.symm st,Ne.symm cur])
  simp [Prefix.saved,slot,st,cur,before]

theorem ExceptAt.delivers (h : ExceptAt (scratch a) s t) : Program.PrefixEq w.params.length s t := by
  refine ⟨h.size.symm,fun j bound => (h.other j ?_).symm⟩
  have ⟨low,high,_⟩ := a.pos.2.2.2.2.2
  simp [scratch]; omega

theorem ExceptAt.replace (h : ExceptAt keys s t) (i : Nat) (v : UInt64) : ExceptAt keys (slot s i v) (slot t i v) := by
  refine ⟨by simp [slot,h.size],fun j ok => ?_⟩
  simp [slot,Array.getElem?_setIfInBounds,h.size,h.other j ok]

theorem ExceptAt.merged (h : ExceptAt (scratch a) s t) (active : At a s d hi i z) (x : UInt8) :
    combined a s z x = combined a t z x := by
  apply Array.ext_getElem?
  intro j
  by_cases wr : a.fields.work = j
  · subst j; simp [combined,sampled,slot,active.work,←h.size]
  by_cases rd : a.fields.sample = j
  · subst j; simp [combined,sampled,slot,wr,active.temp,←h.size]
  have before := h.other j (by simp [scratch,Ne.symm wr,Ne.symm rd])
  simp [combined,sampled,slot,wr,rd,before]

end ViveProofs.Renderer.Views.Prefix
