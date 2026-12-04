-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Lanes.Bounds
import ViveProofs.Renderer.Views.Paint.State

/-! The physical slots needed for a group are the same throughout
    its selected path. Publishing successive last bytes overwrites
    the preceding scratch value and advances the same cursor. -/
namespace ViveProofs.Renderer.Views.Lanes
open Vive C.Views C.Views.Lanes
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len : UInt64} {a : Descriptor} {heap : Heap}
open Paint (slot)
open Workers (WordVal)

def limit (vars : Vars) (s : Slots) : Limit → Option UInt64
  | .fixed n => some n
  | .arg p => (word? vars p).bind (readWord s)

theorem from_limit (h : limit vars s x = some n) : WordVal (lookup vars s) x.expr n := by
  cases x with
  | fixed k => cases h; exact eval_literal (word_range _)
  | arg p =>
    obtain ⟨i,h,hit⟩ := Option.bind_eq_some.mp h
    exact cell h hit

theorem fixed (apart : Limit.apart f vars x) (one : idx = f.cursor ∨ idx = f.last) :
    limit vars (slot s idx v) x = limit vars s x := by
  cases x with
  | fixed => rfl
  | arg key =>
    cases read : word? vars key with
    | none => simp [limit,read]
    | some k =>
      have e : k ≠ f.cursor ∧ k ≠ f.last := by simpa [Limit.apart,read] using apart
      have ne : idx ≠ k := by rcases one with rfl | rfl <;> omega
      simp [limit,read,slot,readWord,ne]

variable {k : Shape w p}

abbrev temp (k : Shape w p) (s : Slots) (x : UInt8) := slot s k.pos.last x.toUInt64
abbrev written (k : Shape w p) (s : Slots) (x : UInt8) (pos : UInt64) := slot (temp k s x) k.pos.cursor pos

structure At (k : Shape w p) (s : Slots) (data : Descriptor) (pos bound : UInt64) : Prop where
  extent : w.vars.length ≤ s.size
  start : readWord s k.pos.cursor = some pos
  stop : limit w.vars s p.range.limit = some bound
  region : readView s k.pos.source = some data
  total : ∀ dst, p.target = some dst → (readWord s k.acc).isSome

theorem ready (k : Shape w p) (selected : p.target = some dst) :
    word? w.vars dst = some k.acc ∧ k.acc ≠ k.pos.cursor ∧ k.acc ≠ k.pos.source ∧ k.acc ≠ k.pos.last ∧
      p.range.limit.away w.vars k.acc := by
  simpa [validTarget,selected] using k.ready

variable (h : At k s a i end_)
include h

theorem At.idx : k.pos.cursor < s.size := Paint.bound h.start

theorem At.ix : k.pos.last < s.size := Nat.lt_of_lt_of_le (word_bound k.valid.2.1) h.extent

theorem At.index : WordVal (lookup w.vars s) (word p.range.cursor) i := cell k.valid.1 h.start

theorem At.stopAt : WordVal (lookup w.vars s) p.range.limit.expr end_ := from_limit h.stop

theorem At.descriptor : getView w.vars s p.range.source = some a := by
  simp [getView,k.valid.2.2.1,h.region]

theorem At.keep (x) : At k (temp k s x) a i end_ := by
  obtain ⟨_,_,_,_,foot,sep,ap⟩ := k.valid
  refine ⟨by simpa [temp,slot] using h.extent,?_,?_,?_,?_⟩
  · simpa [temp,slot,readWord,Ne.symm sep] using h.start
  · rw [temp,fixed ap (.inr rfl)]; exact h.stop
  · simpa [temp,slot,readView,Ne.symm foot] using h.region
  · intro dst sel; simpa [temp,slot,readWord,Ne.symm (ready k sel).2.2.2.1] using h.total dst sel

theorem At.increment (j) : At k (slot s k.pos.cursor j) a j end_ := by
  obtain ⟨_,_,_,foot,_,_,ap⟩ := k.valid
  refine ⟨by simpa [slot] using h.extent,by simp [slot,readWord,h.idx],?_,?_,?_⟩
  · rw [fixed ap (.inl rfl)]; exact h.stop
  · simpa [slot,readView,Ne.symm foot] using h.region
  · intro dst sel; simpa [slot,readWord,Ne.symm (ready k sel).2.1] using h.total dst sel

theorem At.wrote (x j) : At k (written k s x j) a j end_ := (h.keep x).increment j

theorem At.replaced (b x j t) : written k (written k s b j) x t = written k s x t := by
  have neq : k.pos.cursor ≠ k.pos.last := k.valid.2.2.2.2.2.1
  apply Array.ext_getElem?
  intro n
  by_cases h₁ : k.pos.cursor = n
  · subst n; simp [written,temp,slot,h.idx]
  by_cases h₂ : k.pos.last = n
  · subst n; simp [written,temp,slot,h.ix,neq]
  · simp [written,temp,slot,h₁,h₂]
end ViveProofs.Renderer.Views.Lanes
