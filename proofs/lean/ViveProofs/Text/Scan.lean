-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan
import ViveProofs.Text.Encoding
import ViveProofs.Text.Trim

namespace ViveProofs.Text

private theorem narrow (h : c.toNat < 128) : Char.ofUInt8 (lead c) = c := by
  simp only [lead, ascii_encoding (by omega : c.toNat ≤ 127), List.getElem_cons_zero]
  apply Char.ext
  apply UInt32.toNat_inj.mp
  simp [Char.ofUInt8, Nat.toUInt8, UInt8.toNat_ofNat']
  change c.toNat % 256 = c.toNat
  omega

theorem Suffix.scalarAt (h : Suffix s i (c :: cs)) : Vive.Text.scalarAt s i = c := by
  rw [Vive.Text.scalarAt,dif_pos h.inside,h.getByte]
  dsimp only
  split
  · next small => exact narrow ((lead_value c).mp small)
  · exact h.char

theorem Suffix.scan_all (h : Suffix s i cs) :
    Vive.Text.scan s p i = s.utf8ByteSize ↔ ∀ c ∈ cs, p c = true := by
  induction cs generalizing i with
  | nil => rw [Vive.Text.scan,dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _),h.empty]; simp
  | cons c cs ih =>
    rw [Vive.Text.scan,dif_pos h.inside,h.scalarAt]
    dsimp only
    by_cases ok : p c
    · simp [ok,ih h.tail]
    · simp [ok,Nat.ne_of_lt h.inside]

theorem Suffix.scan (h : Suffix s i cs) :
    Vive.Text.scan s p i = i + width (cs.takeWhile p) := by
  induction cs generalizing i with
  | nil => rw [Vive.Text.scan,dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _)]; simp
  | cons c cs ih =>
    rw [Vive.Text.scan,dif_pos h.inside,h.scalarAt]
    dsimp only
    by_cases ok : p c
    · simp [ok,ih h.tail,Nat.add_assoc]
    · simp [ok]

theorem before_eq (s : String) (delimiter : Char) : Vive.Text.before s delimiter = s.takeWhile (· != delimiter) := by
  rw [Vive.Text.before,(Suffix.start s).scan,takeWhile]
  let p := fun c => c != delimiter
  have cut : Suffix s 0 (s.toList.takeWhile p ++ s.toList.dropWhile p) := by
    rw [List.takeWhile_append_dropWhile]
    exact Suffix.start s
  exact cut.extract

end ViveProofs.Text
