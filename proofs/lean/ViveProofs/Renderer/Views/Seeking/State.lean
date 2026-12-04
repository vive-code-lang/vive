-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Seeking.Shape
import ViveProofs.Renderer.Views.Lanes.State

/-! The needle and bound keep their initial meanings across
    the search. Publishing a later byte replaces both intermediate
    scratch writes, leaving every other slot unchanged. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len key : UInt64} {a : Descriptor} {heap : Heap}
open Paint (slot)
open Workers (WordVal)
open Lanes (limit from_limit fixed)
open C.Views.Lanes (word)

variable {k : Shape w p}

abbrev temp (k : Shape w p) (s : Slots) (x : UInt8) := slot s k.pos.last x.toUInt64
abbrev written (k : Shape w p) (s : Slots) (x : UInt8) (pos : UInt64) := slot (temp k s x) k.pos.cursor pos

structure At (k : Shape w p) (s : Slots) (data : Descriptor) (pos bound needle : UInt64) : Prop where
  extent : w.vars.length ≤ s.size
  start : readWord s k.pos.cursor = some pos
  stop : limit w.vars s p.limit = some bound
  needle : limit w.vars s p.key = some needle
  region : readView s k.pos.source = some data

variable (h : At k s a i end_ key)
include h

theorem At.idx : k.pos.cursor < s.size := Paint.bound h.start

theorem At.ix : k.pos.last < s.size := Nat.lt_of_lt_of_le (word_bound k.valid.2.1) h.extent

theorem At.index : WordVal (lookup w.vars s) (word p.cursor) i := cell k.valid.1 h.start

theorem At.stopAt : WordVal (lookup w.vars s) p.limit.expr end_ := from_limit h.stop

theorem At.argument : WordVal (lookup w.vars s) p.key.expr key := from_limit h.needle

theorem At.possible (ok : p.query.permit key x = some true) : C.Views.Seeking.possible p x := by
  unfold C.Views.Seeking.possible
  cases q : p.query with
  | needle =>
    cases seek : p.key with
    | arg id => simp
    | fixed n =>
      have same : n = key := by simpa [limit,seek] using h.needle
      simpa [same,Query.permit,q] using ok
  | while_ e =>
    simp only [q,Query.permit] at ok
    simp [Query.permit,ok]

theorem At.descriptor : getView w.vars s p.view = some a := by
  simp [getView,k.valid.2.2.1,h.region]

theorem At.keep (x) : At k (temp k s x) a i end_ key := by
  obtain ⟨_,_,_,_,foot,sep,ap,key_⟩ := k.valid
  refine ⟨by simpa [temp,slot] using h.extent,?_,?_,?_,?_⟩
  · simpa [temp,slot,readWord,Ne.symm sep] using h.start
  · rw [temp,fixed ap (.inr rfl)]; exact h.stop
  · rw [temp,fixed key_ (.inr rfl)]; exact h.needle
  · simpa [temp,slot,readView,Ne.symm foot] using h.region

theorem At.increment (j) : At k (slot s k.pos.cursor j) a j end_ key := by
  obtain ⟨_,_,_,foot,_,_,ap,key_⟩ := k.valid
  refine ⟨by simpa [slot] using h.extent,by simp [slot,readWord,h.idx],?_,?_,?_⟩
  · rw [fixed ap (.inl rfl)]; exact h.stop
  · rw [fixed key_ (.inl rfl)]; exact h.needle
  · simpa [slot,readView,Ne.symm foot] using h.region

theorem At.wrote (x j) : At k (written k s x j) a j end_ key := (h.keep x).increment j

theorem At.commit (x j) : p.commit w.vars s x j = some (written k s x j) := by
  simp [Plan.commit,Paint.storeSlot k.valid.2.1 h.ix,Paint.storeSlot k.valid.1 (h.keep x).idx]

theorem At.replaced (b x j t) : written k (written k s b j) x t = written k s x t := by
  have neq : k.pos.cursor ≠ k.pos.last := k.valid.2.2.2.2.2.1
  apply Array.ext_getElem?
  intro n
  by_cases h₁ : k.pos.cursor = n
  · subst n; simp [written,temp,slot,h.idx]
  by_cases h₂ : k.pos.last = n
  · subst n; simp [written,temp,slot,h.ix,neq]
  · simp [written,temp,slot,h₁,h₂]

end ViveProofs.Renderer.Views.Seeking
