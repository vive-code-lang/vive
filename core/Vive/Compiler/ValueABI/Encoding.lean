-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Shape
import Vive.Core.IR.Integer

/-!
# Canonical encoding of a copyable value

A value carries mathematical integers, ordered products and one selected
variant payload. The declaration supplies field names and domains.
Encoding uses one two's-complement word per integer, then concatenates
fields. A variant's declaration index precedes its payload and padding.
-/

namespace Vive.Compiler.ValueABI
open Core (intWord)

def InDomain (d : Domain) (v : Int) := d.lower ≤ v ∧ v ≤ d.upper

theorem decode_intWord (h : representable d) (hv : InDomain d v) : decode d (intWord v) = v := by
  unfold representable at h
  unfold InDomain at hv
  simp only [decode, intWord, UInt64.toNat_ofNat']
  split at h <;> split <;> omega

theorem intWord_decode (d : Domain) (w : UInt64) : intWord (decode d w) = w := by
  apply UInt64.toNat_inj.mp
  simp only [decode, intWord, UInt64.toNat_ofNat']
  have := w.toNat_lt
  split <;> omega

def window (w : Words) (start count : Nat) := (List.range' start count).map w

@[simp] theorem window_size (w : Words) (start count : Nat) :
    (window w start count).length = count := by simp [window]

theorem window_head (w : Words) (start n : Nat) :
    window w start (n+1) = w start :: window w (start+1) n := by simp [window,List.range'_succ]

theorem window_add (w : Words) (start n k : Nat) :
    window w start (n+k) = window w start n ++ window w (start+n) k := by
  simp [window,← List.range'_append_1, List.map_append]

theorem padding_iff (n : Nat) : padding w i n ↔ window w i n = List.replicate n 0 := by
  unfold padding
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro k hk _
    simp only [window_size] at hk
    simpa [window] using h k hk
  · intro h j hj
    have := congrArg (fun l => l[j]?) h
    simpa [window, hj] using this

theorem Arms.payload {as : Arms} (pick : as.at? tag first = some item) :
    first ≤ tag ∧ tag < first+as.count ∧ item.width ≤ as.width ∧ sizeOf item < sizeOf as := by
  cases as with
  | last a =>
    simp only [at?] at pick
    split at pick <;> cases pick
    simp [count, width, ‹tag = first›]
  | more a tail =>
    simp only [at?] at pick
    split at pick
    · cases pick
      simp [count,width,‹tag = first›]
      omega
    · obtain ⟨lo,hi,w,s⟩ := payload pick
      simp only [count,width,Arms.more.sizeOf_spec]
      omega

theorem Arms.payloadValid {as : Arms} (good : as.valid) (pick : as.at? tag first = some a) :
    a.valid := by
  cases as with
  | last _ =>
    simp only [at?] at pick
    split at pick <;> cases pick
    exact good
  | more _ _ =>
    simp only [at?] at pick
    split at pick
    · cases pick; exact good.1
    · exact payloadValid good.2 pick

inductive Datum where
  | empty
  | integer (n : Int)
  | pair (first rest : Datum)
  | variant (tag : Nat) (payload : Datum)
  deriving Repr, DecidableEq

inductive Encoding : Shape → Datum → List UInt64 → Prop
  | empty : Encoding .empty .empty []
  | integer (ok : InDomain d x) : Encoding (.scalar d) (.integer x) [intWord x]
  | pair (a : Encoding h v xs) (b : Encoding t u ys) : Encoding (.product h t) (.pair v u) (xs++ys)
  | variant (pick : as.at? tag 0 = some a) (item : Encoding a v xs) :
      Encoding (.variant as) (.variant tag v) (tag.toUInt64 :: (xs ++ List.replicate (as.width - a.width) 0))

theorem Encoding.size (e : Encoding s d ws) : ws.length = s.width := by
  induction e with
  | empty | integer => rfl
  | pair _ _ l r => simp [Shape.width,l,r]
  | variant pick _ ih =>
    have := (Arms.payload pick).2.2.1
    simp [Shape.width,ih]; omega

theorem Encoding.unique (a : Encoding s d xs) (b : Encoding s d ys) : xs = ys := by
  induction a generalizing ys with
  | empty | integer => cases b; rfl
  | pair _ _ l r => cases b with | pair x y => rw [l x, r y]
  | variant tag _ ih =>
    cases b with
    | variant found other =>
      cases Option.some.inj (tag.symm.trans found)
      rw [ih other]

end Vive.Compiler.ValueABI
