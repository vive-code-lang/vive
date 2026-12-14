-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall.Typed
import ViveProofs.Text.Hex
import ViveProofs.Text.Prefix

namespace ViveProofs.Wire.Hex
open Vive.Core (Slot Ty)
open Vive.Compiler.HostCall (decodeHex Argument)
open Vive.Core.ByteLiterals (hex appendHexByte)
open Text (Suffix)

private theorem done (h : Suffix s i []) : s.atEnd ⟨i⟩ := by
  simp [String.atEnd,h.empty]

private theorem live (h : Suffix s i (c::cs)) : ¬ s.atEnd ⟨i⟩ :=
  fun e => Nat.not_le.mpr h.inside (of_decide_eq_true e)

private theorem loop (h : Suffix s i cs) (out : ByteArray) :
    (decodeHex.loop s ⟨i⟩ out).toOption.map (·.data.toList) =
      (Text.Hex.decode cs).map (out.data.toList ++ ·) := by
  cases cs with
  | nil =>
    rw [decodeHex.loop,dif_pos (done h)]
    simp [Text.Hex.decode,Except.toOption]
  | cons a tail =>
    rw [decodeHex.loop, dif_neg (live h)]
    cases tail with
    | nil =>
      have end_ : s.atEnd (s.next' ⟨i⟩ (live h)) := done h.next_tail
      simp only [dif_pos end_,Text.Hex.decode]
      rfl
    | cons b tail =>
      have more : ¬s.atEnd (s.next' ⟨i⟩ (live h)) := live h.next_tail
      simp only [dif_neg more]
      have fst : s.get' ⟨i⟩ (live h) = a := h.char
      have snd : s.get' (s.next' ⟨i⟩ (live h)) more = b := h.next_tail.char
      rw [fst,snd,Text.Hex.decode]
      cases hex a with
      | none => simp [Except.toOption]
      | some high =>
        cases hex b with
        | none => simp [Except.toOption]
        | some low =>
          let v := (high * 16 + low).toUInt8
          let pos := s.next (s.next ⟨i⟩)
          change (decodeHex.loop s ⟨pos.byteIdx⟩ (out.push v)).toOption.map _ = _
          rw [loop (i := pos.byteIdx) h.next_tail.next_tail]
          cases Text.Hex.decode tail <;> simp [ByteArray.push,v]
termination_by cs.length

/-- The host reader and the character-pair decoder agree on refusal and on every byte. -/
theorem decoded (s : String) :
    (decodeHex s).toOption.map (·.data.toList) = Text.Hex.decode s.toList := by
  have h := loop (Suffix.start s) (ByteArray.emptyWithCapacity (s.utf8ByteSize / 2))
  change (decodeHex s).toOption.map (·.data.toList) = (Text.Hex.decode s.toList).map (fun xs => xs) at h
  simpa using h

private theorem encoded (b : ByteArray) : decodeHex (Text.Hex.encode b.data.toList) = .ok b := by
  have exact_ := decoded (Text.Hex.encode b.data.toList)
  rw [Text.Hex.roundtrip] at exact_
  cases h : decodeHex (Text.Hex.encode b.data.toList) with
  | error _ => simp [h,Except.toOption] at exact_
  | ok bytes =>
    simp [h,Except.toOption] at exact_
    cases bytes
    cases b
    simp_all

/-- Rebinding the rendered hex window recovers precisely the selected bytes. -/
theorem roundtrip (bs : ByteArray) (ordered : lo ≤ hi) (bound : hi ≤ bs.size) :
    let s := bs.foldl appendHexByte "hex:" lo hi
    s.startsWith "hex:" ∧ decodeHex (s.drop 4) = .ok (bs.extract lo hi) := by
  rw [Text.Hex.appended_window bs _ ordered bound]
  constructor
  · exact (Text.startsWith_iff _ _).mpr ⟨_, rfl⟩
  · have drop (body : String) : ("hex:" ++ body).drop 4 = body :=
      String.ext (Text.drop_eq _ _)
    rw [drop, encoded]

private theorem window_cases {t : Ty} (h : t.isWindow) :
    t = .bytes ∨ t = .mutbytes ∨ (∃ w fmt, t = .packedBytes w fmt) ∨ ∃ w elem, t = .view w elem := by
  cases t <;> first | contradiction | simp

/-- Both argument readers retain the selected bytes and the declared write permission. -/
theorem window_input {s : String} {slot : Slot} (window : slot.ty.isWindow) (pre : s.startsWith "hex:")
    (body : decodeHex (s.drop 4) = .ok bs) :
    let arg := Argument.mk slot.name (.bytes bs slot.ty.isExclusiveView)
    Argument.prepare slot s names = .ok arg ∧ Argument.ofJson slot (.str s) names = .ok arg := by
  delta Argument.ofJson Argument.prepare
  rw [pre,body]
  rcases window_cases window with ty | ty | ⟨_,_,ty⟩ | ⟨_,_,ty⟩ <;> rw [ty] <;> exact ⟨rfl, rfl⟩

end ViveProofs.Wire.Hex
