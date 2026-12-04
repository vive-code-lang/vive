-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Unicode

/-! Canonical encoding writes the shortest header and the
    successive base-64 digits of a Unicode scalar. Decoding
    recovers the original scalar in the exact indicated width. -/
namespace Vive.Core.Reference.Library.UTF8.Encoding

inductive Width where | one | two | three | four deriving DecidableEq
def Width.size : Width → Nat | .one => 1 | .two => 2 | .three => 3 | .four => 4
def shape (n : Nat) := if n<128 then Width.one else if n<2048 then .two else if n<65536 then .three else .four
def len (n : Nat) := (shape n).size
def Width.tag : Width → Nat | .one => 0 | .two => 192 | .three => 224 | .four => 240
def first (w : Width) (n : Nat) := w.tag+n/(64^(w.size-1))
def raw (w : Width) (n i : Nat) :=
  if i=0 then first w n else if i<w.size then 128+n/(64^(w.size-i-1))%64 else 0
def bytes (n : Nat) : Octets := fun i => (raw (shape n) n i).toUInt8
def Width.fits (w : Width) (n : Nat) := match w with
  | .one => n<128 | .two => 128≤n ∧ n<2048 | .three => 2048≤n ∧ n<65536 | .four => 65536≤n ∧ n≤1114111
theorem fit (h : unicode n) : (shape n).fits n := by
  unfold shape; have le := h.1
  split
  · assumption
  split
  · simp only [Width.fits]; omega
  split <;> simp only [Width.fits] <;> omega
theorem count (w : Width) : 1≤w.size ∧ w.size≤4 := by cases w <;> decide
def Header (w : Width) (x : Nat) : Prop := match w with
  | .one => x<128
  | .two => 194≤x ∧ x<224
  | .three => 224≤x ∧ x<240
  | .four => 240≤x ∧ x≤244
private theorem top (w : Width) (v : w.fits n) : Header w (first w n) := by
  cases w <;> simp [first,Header,Width.fits,Width.size,Width.tag] at v ⊢ <;> omega
theorem leads (w : Width) (v : w.fits n) : lead (first w n) ∧ width (first w n)=w.size := by
  have t := top w v
  cases w <;> simp only [Header,Width.size,lead,width] at t ⊢ <;>
    first | omega | split <;> first | omega | split <;> first | omega | split <;> omega
def sum (w : Width) (a b c d : Nat) := match w with
  | .one => a
  | .two => (a-192)*64+(b-128)
  | .three => (a-224)*4096+(b-128)*64+(c-128)
  | .four => (a-240)*262144+(b-128)*4096+(c-128)*64+(d-128)
theorem expand (w : Width) (t : Header w a) : number a b c d=sum w a b c d := by
  cases w <;> simp only [Header] at t
  · simp [number,sum,t]
  · simp [number,sum,show ¬a<128 by omega,t.2]
  · simp [number,sum,show ¬a<128 by omega,show ¬a<224 by omega,t.2]
  · simp [number,sum,show ¬a<128 by omega,show ¬a<224 by omega,show ¬a<240 by omega]
theorem value (w : Width) (v : w.fits n) :
    number (first w n) (raw w n 1) (raw w n 2) (raw w n 3)=n := by
  rw [expand w (top w v)]
  cases w
  · simp [sum,first,Width.tag,Width.size]
  · change (192+n/64-192)*64+(128+n/1%64-128)=n; omega
  · change (224+n/4096-224)*4096+(128+n/64%64-128)*64+(128+n/1%64-128)=n; omega
  · change (240+n/262144-240)*262144+(128+n/4096%64-128)*4096+(128+n/64%64-128)*64+(128+n/1%64-128)=n; omega
theorem minor (w : Width) (v : w.fits n) : minValue w.size≤n := by
  cases w <;> simp [Width.fits,Width.size,minValue] at * <;> omega
theorem tail (w : Width) (t : 0<i) (h : i<w.size) : continuation (raw w n i) := by
  unfold continuation raw; rw [if_neg (by omega),if_pos h]; omega
theorem byte (w : Width) (v : w.fits n) (i) : raw w n i<256 := by
  have lead_ := (leads w v).1; unfold lead at lead_
  unfold raw; split
  · omega
  · split <;> omega
theorem represented (h : unicode n) (i) : (bytes n i).toNat=raw (shape n) n i :=
  UInt8.toNat_ofNat_of_lt' (byte _ (fit h) _)
theorem initial (h : unicode n) : head (bytes n)=first (shape n) n := represented h 0
theorem width_ (h : unicode n) : UTF8.size (bytes n)=len n := by rw [UTF8.size,initial h]; exact (leads _ (fit h)).2
theorem decoded (h : unicode n) : codePoint (bytes n)=n := by
  rw [codePoint,initial h,represented h,represented h,represented h]; exact value _ (fit h)
theorem scalar (h : unicode n) : Scalar (bytes n) (len n) := by
  apply scalar_iff.mpr
  let w := shape n
  have hd := (leads w (fit h)).1
  have head_ : header (head (bytes n)) := by rw [initial h]; unfold lead w at hd; unfold header; omega
  have each (i) (t : 0<i) (lower : i<UTF8.size (bytes n)) : continuation (bytes n i).toNat := by
    rw [width_ h] at lower
    rw [represented h]; exact tail _ t lower
  have data : tailBytes (UTF8.size (bytes n)) (bytes n 1).toNat (bytes n 2).toNat (bytes n 3).toNat :=
    ⟨each 1 (by decide),each 2 (by decide),each 3 (by decide)⟩
  refine ⟨Nat.le_of_eq (width_ h),head_,data,?_,?_⟩
  · change unicode (codePoint (bytes n)); rw [decoded h]; exact h
  · change minValue (UTF8.size (bytes n)) ≤ codePoint (bytes n)
    rw [width_ h,decoded h]; exact minor _ (fit h)

end Vive.Core.Reference.Library.UTF8.Encoding
