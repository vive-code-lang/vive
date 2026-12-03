-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Selection
import Vive.Core.Native.ObjectC.Addresses

namespace Vive.Core.Native.ObjectC
open C.Objects Reference Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {s : ObjectShape} {src dst : ByteArray} {from_ to_ : Nat} {whole : Bool}

theorem copies_fit (ok : aligned s) : (copies whole s).fits id s.layout.size := by
  unfold Script.fits
  cases whole
  · change ((block s).moves.run []).all _ = true
    rw [Body.moves_run,List.all_map,List.all_eq_true]
    intro a hit
    exact decide_eq_true (by simpa using (footprint ok hit).2)
  · simp [copies,Copies.whole,Script.run,Position.eval]

theorem checks_fit (ok : aligned s) : (block s).checks.fits Check.width s.layout.size := by
  rw [Script.fits,Body.checks,Body.expanded,List.all_flatMap,List.all_eq_true]
  intro a hit
  have room := (footprint ok hit).2
  simp [events,Atom.checks,Function.comp_def,show a.offset+a.atom.width ≤ s.layout.size by omega]

theorem checks_exec (ok : Printable s) (fit : from_+s.layout.size ≤ src.size) :
    (block s).checks.exec src from_ s.layout.size = some (readObject s src from_).isSome := by
  simp [Checks.exec,guard,fit,checks_fit ok.1,Body.checks_apply,valid ok.2]

theorem copies_exec (ok : aligned s) (input : from_+s.layout.size ≤ src.size) (output : to_+s.layout.size ≤ dst.size) :
    (copies whole s).exec src dst from_ to_ s.layout.size = some ((copies whole s).apply src dst from_ to_) := by
  simp [Copies.exec,guard,input,output,copies_fit ok]

@[simp] theorem copies_size : ((copies whole s).apply src dst from_ to_).size = dst.size := by
  cases whole <;> simp [copies,Copies.whole_apply,Body.moves_apply,Body.copy]

theorem copies_byte (ok : aligned s) (input : from_+s.layout.size ≤ src.size) (output : to_+s.layout.size ≤ dst.size)
    (hit : MemberByte i s 0) : ((copies whole s).apply src dst from_ to_).data[to_+i]? = src.data[from_+i]? := by
  cases whole
  · change ((block s).moves.apply src dst from_ to_).data[to_+i]? = _
    rw [Body.moves_apply]
    exact moved ok input output hit
  · change (memcpy src dst from_ to_ s.layout.size).data[to_+i]? = _
    have := hit.inside
    exact memcpy_in (by omega) (by omega) (by omega)

def temporary (whole : Bool) (s : ObjectShape) (src : ByteArray) (pos : Nat) (scratch : Nat → UInt8) :=
  (copies whole s).apply src (buffer s.layout.size scratch) pos 0

@[simp] theorem temporary_size : (temporary whole s src from_ scratch).size = s.layout.size := by
  simp [temporary]

/-- A whole-object memcpy and separate scalar loads agree on the
    logical result for arbitrary source and temporary padding. -/
theorem temporary_decode (ok : aligned s) (input : from_+s.layout.size ≤ src.size) :
    readObject s (temporary whole s src from_ scratch) 0 = readObject s src from_ :=
  decode_same ok (by simp) input (fun _ hit => copies_byte ok input (by simp) hit)

theorem temporary_exec (ok : aligned s) (input : from_+s.layout.size ≤ src.size) :
    (copies whole s).exec src (buffer s.layout.size scratch) from_ 0 s.layout.size =
      some (temporary whole s src from_ scratch) := copies_exec ok input (by simp)

theorem store_exec (ok : aligned s) (input : s.layout.size ≤ src.size) (output : to_+s.layout.size ≤ dst.size)
    (value : Image Pattern (fetch src) s 0 item) :
    (block s).moves.exec src dst 0 to_ s.layout.size = some (writeObject s dst to_ item) := by
  have actual := copies_exec (whole := false) ok (show 0+s.layout.size ≤ src.size by omega) output
  simpa [copies,Body.moves_apply,copied ok (by omega) output value] using actual

end Vive.Core.Native.ObjectC
