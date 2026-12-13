-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Text.Hex
import ViveProofs.Text.Cursor

/-! A normalized byte contributes two header digits and one escaped
    byte in a physical literal. -/
namespace ViveProofs.Text.Hex
open ViveProofs.Grammar.ByteLiterals

def escaped (b : UInt8) := ['\\','x'] ++ digits b

private theorem escape_byte (b : UInt8) (tail : Body true rest bs) :
    Body true (escaped b ++ rest) (b :: bs) := by
  have valid (d : Nat) (h : d < 16) : Nibble d.digitChar d :=
    hex_iff.mp ((by decide : ∀ i : Fin 16, Vive.Core.ByteLiterals.hex i.val.digitChar = some i.val) ⟨d,h⟩)
  have bound := b.toNat_lt
  have high := valid (b.toNat/16) (by omega)
  have low := valid (b.toNat%16) (by omega)
  have same : octet (b.toNat/16) (b.toNat%16) = b := by
    have restore : 16*(b.toNat/16)+b.toNat%16 = b.toNat := by omega
    simp [octet,restore]
  simpa [escaped,digits,same] using Body.hex high low tail

theorem literal_body (data : List UInt8) : Body true (data.flatMap escaped ++ ['"']) data := by
  induction data with
  | nil => exact Body.endMark
  | cons b xs ih => simpa [List.append_assoc] using escape_byte b ih

/-- Each normalized byte occupies two ASCII digits in the header. -/
theorem encoded_size (data : List UInt8) : (encode data).utf8ByteSize = 2*data.length := by
  have digitWidth (n : Nat) (h : n < 16) : n.digitChar.utf8Size = 1 :=
    (by decide : ∀ i : Fin 16, i.val.digitChar.utf8Size = 1) ⟨n,h⟩
  change width (data.flatMap digits) = _
  induction data with
  | nil => rfl
  | cons b xs ih =>
    have bound := b.toNat_lt
    have high := digitWidth (b.toNat/16) (by omega)
    have low := digitWidth (b.toNat%16) (by omega)
    simp only [List.flatMap_cons,width_append,ih,digits,width_cons,high,low,width_nil,List.length_cons]
    omega

theorem joined (parts : List (List UInt8)) : String.join (parts.map encode) = encode parts.flatten := by
  have cat (xs ys : List UInt8) : encode (xs ++ ys) = encode xs ++ encode ys := by
    simp [encode,List.flatMap_append]
    rfl
  have scan (xs : List (List UInt8)) (acc : String) :
      (xs.map encode).foldl (· ++ ·) acc = acc ++ encode xs.flatten := by
    induction xs generalizing acc with
    | nil => simp [encode]
    | cons row tail ih =>
      simp only [List.map_cons,List.foldl_cons,ih,List.flatten_cons,cat,String.append_assoc]
  simp [String.join,scan]

end ViveProofs.Text.Hex
