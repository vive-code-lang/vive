-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Element.Model
import Vive.Core.Reference.Library.PackedKey.From.Model

namespace Vive.Core.Reference.Library.PackedKey
open Bytes.Lanes

def Key.padded (k : Key) := ∀ i,k.size.toNat ≤ i → i/8 < k.data.cells.size → k.octet i=0

theorem Query.padded (r : Query) (id : Nat) : (r.key id).padded := by
  intro i lo hi
  have small : r.len≤i := by simpa [Query.key,UInt64.toNat_ofNat_of_lt' r.sized] using lo
  have fit : i/8<extent r.len := by simpa [Query.key] using hi
  have found : (r.key id).data.cells[i/8]?=some (r.packet (i/8)) := by simp [key,r.get fit]
  unfold Key.octet
  rw [getElem!_def,found]
  change lane (buffer _ (min (r.len-8*(i/8)) 8)) (7-i%8)=0
  rw [raw _ _ (by omega),if_neg (by omega)]

theorem From.Input.padded (x : From.Input) (h : x.valid) : (x.result h).padded :=
  (x.part h).padded _

theorem Zero.Input.blank (x : Zero.Input) (hi : i/8<x.groups) : x.fresh.octet i=0 := by
  simp [Key.octet,Zero.Input.fresh,getElem!_def,Array.getElem?_replicate,hi,bytes,stream,lane,Endian.digit]
theorem Zero.Input.padded (x : Zero.Input) : x.fresh.padded := by
  intro i _ hi
  apply x.blank
  simpa [fresh] using hi
end Vive.Core.Reference.Library.PackedKey
