-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Model

/-! Prepare the second call of a codec round trip on the same
    backing. A decoded word always fits its field. Rewriting
    that word restores the complete incoming memory. -/
namespace Vive.Core.Reference.Library.Endian

def afterWrite (s : Format) (r : Request) (h : r.room) : Request :=
  {r with mem := stored s r,backed := r.backed.imp_right (fun ok => (edited ok r.external h).confined.valid ok)}
def afterRead (s : Format) (r : Request) : Request := {r with value := (packed s r).toUInt64}

theorem decoded (s : Format) (r : Request) (h : r.room) (fit : r.fits) :
    packed s (afterWrite s r h) = r.x := by
  rcases r.backed with empty | live
  · have z : r.n=0 := Nat.eq_zero_of_le_zero (empty ▸ h)
    have v : r.x=0 := by simpa [Request.fits,z,radix] using fit
    change decode _ _ r.n = _
    simp [z,decode,pack,v]
  · exact read_after_write live r.external h fit

theorem asWord (s : Format) (r : Request) (h : r.good) : (afterRead s r).x = packed s r :=
  UInt64.toNat_ofNat_of_lt' (wordFit s r.data h.2)
theorem fitsAgain (s : Format) (r : Request) (h : r.good) : (afterRead s r).fits := by
  unfold Request.fits; rw [asWord s r h]; exact fits ..
theorem restored (s : Format) (r : Request) (valid : r.good) (room : r.room) : stored s (afterRead s r) = r.mem := by
  unfold stored; rw [asWord s r valid]
  exact write_after_read (Request.live valid room) r.external room

end Vive.Core.Reference.Library.Endian
