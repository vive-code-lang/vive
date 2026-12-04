-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Lanes.State
import ViveProofs.Renderer.Views.Lanes.Arithmetic

/-! A group delivers its last sample, combined accumulator and
    new cursor. Repeated deliveries preserve the final sample
    and associate the successive updates of the accumulator. -/
namespace ViveProofs.Renderer.Views.Lanes
open Vive C.Views C.Views.Lanes
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len : UInt64} {a : Descriptor} {heap : Heap}

open Paint (slot)
variable {k : Shape w p} {dst : C.Scalar.Place}
def accumulator (k : Shape w p) (s : Slots) := (readWord s k.acc).getD 0

def adjust (k : Shape w p) (s : Slots) (add : UInt64) :=
  if p.target.isSome then slot s k.acc (p.method.combine (accumulator k s) add) else s

abbrev put (k : Shape w p) (s : Slots) (last : UInt8) (value_ : UInt64) := adjust k (temp k s last) value_
abbrev publish (k : Shape w p) (s : Slots) (last : UInt8) (value_ pos : UInt64) := slot (put k s last value_) k.pos.cursor pos

private theorem away (safe : Limit.away vars d x) : limit vars (slot s d v) x = limit vars s x := by
  cases x with
  | fixed => rfl
  | arg p =>
    unfold Limit.away at safe
    cases hit : word? vars p with
    | none => simp [limit,hit]
    | some k =>
      have ne : k ≠ d := by simpa [hit] using safe
      simp [limit,slot,hit,readWord,Ne.symm ne]

variable (h : At k s a i end_)
include h

theorem At.accValue (sel : p.target = some dst) : readWord s k.acc = some (accumulator k s) := by
  obtain ⟨value_,hit⟩ := Option.isSome_iff_exists.mp (h.total dst sel)
  simp [accumulator,hit]

theorem At.adj (v) : At k (adjust k s v) a i end_ := by
  cases sel : p.target with
  | none => simpa [adjust,sel]
  | some d =>
    obtain ⟨_,idx,src,_,apart⟩ := ready k sel
    have bound := Paint.bound (h.accValue sel)
    simp only [adjust,sel,Option.isSome_some,↓reduceIte]
    exact ⟨by simpa [slot] using h.extent,by simpa [readWord,slot,idx] using h.start,
      by rw [away apart]; exact h.stop,by simpa [slot,readView,src] using h.region,by simp [slot,readWord,bound]⟩

theorem At.put (x v) : At k (Lanes.put k s x v) a i end_ := (h.keep x).adj v

theorem At.published (x v j) : At k (publish k s x v j) a j end_ := (h.put x v).increment j

theorem At.lastPut (x v) : readWord (Lanes.put k s x v) k.pos.last = some x.toUInt64 := by
  cases sel : p.target with
  | none => simp [Lanes.put,temp,adjust,sel,readWord,slot,h.ix]
  | some d => simp [Lanes.put,temp,adjust,sel,readWord,slot,(ready k sel).2.2.2.1,h.ix]

theorem At.adjust (value_) : p.keep w.vars s value_ = some (Lanes.adjust k s value_) := by
  cases sel : p.target with
  | none => simp [Plan.keep,Lanes.adjust,sel]
  | some d =>
    have here := (ready k sel).1
    have x := h.accValue sel
    have old : value (lookup w.vars s) (word d) = some (accumulator k s) := integer (cell here x)
    simp [Plan.keep,Lanes.adjust,sel,old,Paint.storeSlot here (Paint.bound x)]

theorem At.commit (x j v) : p.commit w.vars s j x v = some (publish k s x v j) := by
  simp [Plan.commit,Paint.storeSlot k.valid.2.1 h.ix,(h.keep x).adjust,Paint.storeSlot k.valid.1 (h.put x v).idx]

theorem At.overwrite (b x j u t v) :
    publish k (publish k s b u j) x v t = publish k s x (p.method.combine u v) t := by
  cases sel : p.target with
  | none => simpa [publish,Lanes.put,Lanes.adjust,sel] using h.replaced b x j t
  | some d =>
    have neq : k.pos.cursor ≠ k.pos.last := k.valid.2.2.2.2.2.1
    obtain ⟨_,idx,_,sample,_⟩ := ready k sel
    have bound := Paint.bound (h.accValue sel)
    simp only [publish,Lanes.put,Lanes.adjust,sel,Option.isSome_some,↓reduceIte]
    have nx := Ne.symm idx
    have ny := Ne.symm sample
    apply Array.ext_getElem?
    intro n
    by_cases hc : k.pos.cursor = n
    · subst n; simp [temp,slot,h.idx]
    by_cases hl : k.pos.last = n
    · subst n; simp [temp,slot,h.ix,neq,sample]
    by_cases ha : k.acc = n
    · subst n
      simp [temp,accumulator,slot,readWord,nx,ny,bound,assoc]
    · simp [temp,slot,ha,hc,hl]

end ViveProofs.Renderer.Views.Lanes
