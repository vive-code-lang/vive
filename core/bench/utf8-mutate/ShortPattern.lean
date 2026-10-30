import Std

namespace Vive.Std.Utf8

/-- The decoder makes every tail byte a continuation and gives an ASCII
    lead no tail. Finding an ASCII byte anywhere in such a scalar identifies
    its entire extent, so both ends of the one-byte match are boundaries. -/
theorem matched_ascii_extent (start localIndex lead value : Nat) (tail : List Nat)
    (asciiLead : lead < 128 → tail = [])
    (continuations : ∀ b ∈ tail, 128 ≤ b)
    (found : (lead :: tail)[localIndex]? = some value) (ascii : value < 128) :
    start + localIndex = start ∧
      start + localIndex + 1 = start + (lead :: tail).length := by
  cases localIndex with
  | zero =>
    have same : lead = value := by simpa using found
    have noTail := asciiLead (same ▸ ascii)
    simp [noTail]
  | succ i =>
    have item : tail[i]? = some value := by simpa using found
    have high := continuations value (List.mem_of_getElem? item)
    omega

/-- A packed sample containing a first byte, a shared middle and a last
    byte yields the two adjacent equal-width big-endian windows. -/
theorem adjacent_short_words (first middle last place : Nat)
    (fits : middle < place) (byte : last < 256) :
    let sample := (first * place + middle) * 256 + last
    sample / 256 = first * place + middle ∧
      sample % (place * 256) = middle * 256 + last := by
  dsimp only
  constructor
  · omega
  · have room : middle * 256 + last < place * 256 := by omega
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt room]

end Vive.Std.Utf8

#print axioms Vive.Std.Utf8.matched_ascii_extent
#print axioms Vive.Std.Utf8.adjacent_short_words
