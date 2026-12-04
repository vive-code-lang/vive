-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Encoding.Pack

/-! Decoding a valid scalar and re-encoding its value preserves
    the exact width and every original byte. -/
namespace Vive.Core.Reference.Library.UTF8.Encoding

def incoming (a : Nat) := if a<128 then Width.one else if a<224 then .two else if a<240 then .three else .four
private theorem incoming_size (a : Nat) : (incoming a).size=width a := by
  unfold incoming width; split <;> first | rfl | split <;> first | rfl | split <;> rfl
private theorem header_ (a : Nat) (v : lead a) : Header (incoming a) a := by
  unfold incoming; unfold lead at v
  split
  · assumption
  split
  · unfold Header; omega
  split <;> unfold Header <;> omega
theorem Width.select {w : Width} (eq : w.fits n) : shape n=w := by
  cases w <;> unfold shape <;> simp only [Width.fits] at eq <;>
    split <;> first | rfl | omega | split <;> first | rfl | omega | split <;> first | rfl | omega

private theorem recode (w : Width) (hd : Header w a) (ts : tailBytes w.size b c d)
    (eq : n=sum w a b c d) (min : minValue w.size≤n) (max : n≤1114111) :
    w.fits n ∧ raw w n 0=a ∧ (1<w.size → raw w n 1=b) ∧ (2<w.size → raw w n 2=c) ∧ (3<w.size → raw w n 3=d) := by
  cases w <;>
    simp [Header,tailBytes,continuation,sum,minValue,Width.size,Width.fits,raw,first,Width.tag] at hd ts eq min ⊢ <;> omega
theorem restore (ok : Scalar f n) : len (codePoint f)=UTF8.size f ∧ Agree (bytes (codePoint f)) f (UTF8.size f) := by
  let w := incoming (head f)
  have width_ : w.size=UTF8.size f := incoming_size _
  have hd := header_ _ ok.begins
  have ts : tailBytes w.size (f 1).toNat (f 2).toNat (f 3).toNat := by
    rw [width_]; exact (scalar_iff.mp ok).2.2.1
  have eq : codePoint f=sum w (head f) (f 1).toNat (f 2).toNat (f 3).toNat := expand w hd
  obtain ⟨fit,a,b,c,d⟩ := recode w hd ts eq (width_.symm ▸ ok.unicode.2) ok.unicode.1.1
  have chosen := Width.select fit
  refine ⟨by rw [len,chosen,width_],fun i h => ?_⟩
  apply UInt8.toNat_inj.mp
  rw [represented ok.unicode.1,chosen]
  rw [←width_] at h
  have := count w
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact a
  · exact b h
  · exact c h
  · exact d h
theorem reproduced (s : Scalar f n) : wire (codePoint f) = Bytes.Lanes.buffer f (UTF8.size f) := by
  obtain ⟨len_,same⟩ := restore s
  rw [wire,len_]
  apply Bytes.Lanes.equal; intro i lt
  rw [Bytes.Lanes.raw _ _ lt,Bytes.Lanes.raw _ _ lt]
  split
  · apply same; assumption
  · rfl

end Vive.Core.Reference.Library.UTF8.Encoding
