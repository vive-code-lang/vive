-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.SpanCopy.State
import Vive.C.Views.SpanCopy.Path

/-! Each completed visit fills its scratch slots. Agreement on
    all other slots suffices to produce identical complete frames
    after one final visit with the same sampled byte. -/
namespace ViveProofs.Renderer.Views.SpanCopy
open Vive C.Views C.Views.SpanCopy
open Workers (WordVal)
open C.Views.Lanes (word)
open Paint (slot)
variable {w : Worker} {p : Plan} {a : Template w p} {s : Slots} {j : Job} {i : UInt64}

def val (j : Job) (i : UInt64) (b : UInt8) : Part → UInt64
  | .address d => (j.side d).pos i
  | .sample => b.toUInt64

def board (s : Slots) (j : Job) (i : UInt64) (b : UInt8) : Edits → Slots
  | [] => s
  | (key,part_) :: es => slot (board s j i b es) key (val j i b part_)

abbrev publish (a : Template w p) (es : Edits) (s : Slots) (j : Job) (i : UInt64) (b : UInt8) :=
  slot (board s j i b es) a.cursor (i+1)

abbrev Fits (a : Template w p) (es : Edits) := ∀ e ∈ es, e.1 < w.vars.length ∧ privateSlot a e.1

theorem Fits.add (h : Fits a es) (where_ : Slot a key idx kind) : Fits a ((idx,v)::es) := by
  intro item hit
  rcases List.mem_cons.mp hit with rfl | hit
  · cases kind
    · exact ⟨number_bound where_.1,where_.2⟩
    · exact ⟨word_bound where_.1,where_.2⟩
  · exact h item hit

theorem Fits.tail (h : Fits a (x::es)) : Fits a es := fun t ok => h t (.tail _ ok)

@[simp] theorem Fits.empty (a : Template w p) : Fits a [] := by simp [Fits]

theorem valid (path_ : Path a target loc phase es n) (initial : Fits a es) : Fits a target := by
  induction path_ with
  | done => exact initial
  | more _ row _ ih =>
    apply ih
    cases row with
    | address _ _ ok | sample _ _ ok => exact initial.add ok
    | _ => exact initial

theorem At.on (h : At a s j i) (fits : Fits a es) (b) : At a (board s j i b es) j i := by
  induction es with
  | nil => exact h
  | cons x es ih =>
    obtain ⟨n,tag_⟩ := x
    exact (ih fits.tail).scratch (fits (n,tag_) (.head es)).2 _

theorem At.published (h : At a s j i) (fits : Fits a es) (b) : At a (publish a es s j i b) j (i+1) :=
  (h.on fits b).advance _

private theorem written (initial : w.vars.length ≤ s.size) (ok : Fits a es) :
    (board s j i b es)[k]? = match tag es k with
      | some part_ => some (some (.word (val j i b part_)))
      | none => s[k]? := by
  have size (xs) : (board s j i b xs).size = s.size := by
    induction xs with
    | nil => rfl
    | cons x _ ih => cases x; simpa [board,slot] using ih
  induction es with
  | nil => rfl
  | cons x es ih =>
    obtain ⟨idx,v⟩ := x
    have bound : idx < (board s j i b es).size := by
      rw [size]
      exact Nat.lt_of_lt_of_le (ok (idx,v) (.head es)).1 initial
    by_cases h₁ : k = idx
    · subst k; simp [board,slot,tag,List.lookup_cons,bound]
    · have h₂ := Ne.symm h₁
      have neq : (k == idx) = false := by simp [h₁]
      simpa [board,slot,neq,h₂,tag,List.lookup_cons] using ih ok.tail

theorem wordValue (h : At a s j i) (ok : Fits a es) (hit : tag es k = some v) :
    readWord (board s j i b es) k = some (val j i b v) := by
  simp [readWord,written h.size ok,hit]

abbrev Agrees (a : Template w p) (es : Edits) (before_ after_ : Slots) :=
  ∀ k, k ≠ a.cursor → tag es k = none → before_[k]? = after_[k]?

theorem Agrees.after (start : Agrees a es t s) (h : At a s j i) (ok : Fits a es) :
    Agrees a es t (publish a es s j i b) := by
  intro n neq miss
  simpa [publish,slot,Ne.symm neq,written h.size ok,miss] using start n neq miss

theorem Agrees.shifted (start : Agrees a es s t) (idx) : Agrees a es (slot s a.cursor idx) t := by
  intro n neq miss
  simpa [slot,Ne.symm neq] using start n neq miss

theorem Agrees.same (h : At a s j i) (g : At a t j i) (ok : Fits a es) (before_ : Agrees a es s t) :
    publish a es s j i b = publish a es t j i b := by
  apply Array.ext_getElem?
  intro key
  by_cases eq : a.cursor = key
  · subst key; simp [publish,slot,(h.on ok b).idx,(g.on ok b).idx]
  · cases used : tag es key with
    | some u => simp [publish,slot,eq,written h.size ok,written g.size ok,used]
    | none => simpa [publish,slot,eq,written h.size ok,written g.size ok,used] using before_ key (Ne.symm eq) used

end ViveProofs.Renderer.Views.SpanCopy
