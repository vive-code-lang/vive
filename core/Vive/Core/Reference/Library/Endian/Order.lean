-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Digits

/-! The format maps a digit’s significance to its physical
    byte index. This permutation is its own inverse. Both
    formats therefore inherit the two base-256 round trips. -/
namespace Vive.Core.Reference.Library.Endian

inductive Format where | big | little
  deriving DecidableEq
def Format.all : List Format := [.big,.little]
def Format.name : Format → String | .big => "be" | .little => "le"
def index (s : Format) (n i : Nat) := if s = .big then n-1-i else i
theorem inside (s : Format) (h : i < n) : index s n i < n := by unfold index; split <;> omega
theorem inverse (s : Format) (h : i < n) : index s n (index s n i) = i := by unfold index; split <;> omega
theorem equal_index (s : Format) (a : i<n) (b : j<n) : index s n i = j ↔ i = index s n j := by
  unfold index; split <;> omega

def encode (s : Format) (x n : Nat) : Octets := fun i => digit x (index s n i)
def decode (s : Format) (f : Octets) (n : Nat) := pack (fun i => f (index s n i)) n
theorem fits (s : Format) (f : Octets) (n) : decode s f n < radix n := bounded ..
theorem wordFit (s : Format) (f : Octets) (h : n ≤ 8) : decode s f n < 2^64 :=
  Nat.lt_of_lt_of_le (fits s f n) (limit h)
theorem congr_decode (s : Format) (h : ∀ i<n, f i = g i) : decode s f n = decode s g n :=
  congr_pack (fun _ lt => h _ (inside s lt))

theorem decode_encode (s : Format) (h : x < radix n) : decode s (encode s x n) n = x := by
  unfold decode encode
  have eq : pack (fun i => digit x (index s n (index s n i))) n = pack (digit x) n :=
    congr_pack (fun _ lt => by rw [inverse s lt])
  exact eq.trans (repack x n h)

theorem encode_decode (s : Format) (f : Octets) (h : i<n) : encode s (decode s f n) n i = f i := by
  unfold encode decode; rw [unpack _ (inside s h),inverse s h]

theorem big (f : Octets) (n) : decode .big f (n+1) = 256*decode .big f n+(f n).toNat := by
  have e : tail (fun i => f (index .big (n+1) i)) = fun i => f (index .big n i) := by
    funext i; simp [tail,index]; congr 1; omega
  rw [decode,pack,e]; simp [decode,index,Nat.add_comm]

theorem little (f : Octets) (n) : decode .little f (n+1) = radix n*(f n).toNat + decode .little f n := by
  change pack f (n+1) = _+pack f n
  rw [add_high,Nat.add_comm]

end Vive.Core.Reference.Library.Endian
