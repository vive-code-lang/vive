-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Transfer.Model

/-! The library transfer reads the original bytes of the source
interval. Splitting the resulting storage into complete words
commutes with that snapshot at each byte of each output word. -/
namespace Vive.C.Resources.Transfer

def origin (first dest n i : Nat) := if dest ≤ i ∧ i < dest+n then first+(i-dest) else i

def Effect.originByte (e : Effect) (i : Nat) :=
  match e.transfer with
  | none => i
  | some t => origin t.src t.dst t.bytes i

theorem byte (lane : j < 8) :
    origin (first*8) (dest*8) (n*8) (i*8+j) = origin first dest n i*8+j := by
  unfold origin
  split <;> split <;> omega

def splice (xs : Array α) (first dest n : Nat) :=
  xs.extract 0 dest ++ xs.extract first (first+n) ++ xs.extract (dest+n) xs.size

def Effect.apply (e : Effect) (xs : Array α) :=
  match e.transfer with
  | none => xs
  | some t => splice xs (t.src/8) (t.dst/8) (t.bytes/8)

variable {xs : Array α}

theorem size (src : first+n ≤ xs.size) (dst : d ≤ xs.size) :
    (splice xs first d n).size = max xs.size (d+n) := by
  simp only [splice,Array.size_append,Array.size_extract]
  omega

theorem element (src : first+n ≤ xs.size) (dst : d ≤ xs.size) :
    (splice xs first d n)[i]? = xs[origin first d n i]? := by
  simp only [origin,splice,Array.getElem?_append,Array.getElem?_extract,Array.size_append,Array.size_extract,
    Nat.min_eq_left dst,Nat.min_eq_left src,Nat.min_self,Nat.sub_zero,Nat.add_sub_cancel_left]
  split <;> split <;> split <;> try omega
  · rw [Nat.zero_add]
  · rw [if_pos (by omega)]
  · rw [show d+n+(i-(d+n)) = i by omega]
  · exact (Array.getElem?_eq_none (by omega)).symm

theorem same (src : first+n ≤ xs.size) (dst : d ≤ xs.size) (noop : first = d ∨ n = 0) :
    splice xs first d n = xs := by
  apply Array.ext_getElem?
  intro i
  rw [element src dst]
  have eq : origin first d n i = i := by unfold origin; split <;> omega
  rw [eq]

theorem typed (src : first+n ≤ xs.size) (dst : d ≤ xs.size) (lane : j < 8) :
    let e := Effect.mk size_ (some ⟨op,first*8,d*8,n*8⟩)
    (e.apply xs)[i]? = xs[e.originByte (i*8+j)/8]? ∧ e.originByte (i*8+j)%8 = j := by
  simp only [Effect.apply,Effect.originByte,byte lane]
  have div : (origin first d n i*8+j)/8 = origin first d n i := by omega
  have rem : (origin first d n i*8+j)%8 = j := by omega
  simp [element src dst,div,rem]

theorem reads (len : xs.size = i.storage.len) (done : plan m i 8 = some e) (lane : j < 8) :
    (e.apply xs)[k]? = xs[e.originByte (k*8+j)/8]? ∧ e.originByte (k*8+j)%8 = j := by
  unfold plan at done
  split at done <;> try contradiction
  rename_i reached
  have src : i.first.toNat+i.count ≤ xs.size := by
    have a := reached.1
    have b := reached.2.1
    unfold Input.count
    omega
  have div : (k*8+j)/8 = k := by omega
  have rem : (k*8+j)%8 = j := by omega
  cases m <;> simp only [action] at done <;> split at done <;> cases Option.some.inj done
  · simp [Effect.apply,Effect.originByte,div,rem]
  · have dst : i.dest.toNat+i.count ≤ xs.size := len.symm ▸ reached.2.2
    exact typed src (by omega) lane
  · simp [Effect.apply,Effect.originByte,div,rem]
  · exact typed src (by omega) lane

theorem size_eq (len : xs.size = i.storage.len) (done : plan m i 8 = some e) : (e.apply xs).size = e.len := by
  unfold plan at done
  split at done <;> try contradiction
  rename_i reached
  have src : i.first.toNat+i.count ≤ xs.size := by
    have a := reached.1
    have b := reached.2.1
    unfold Input.count
    omega
  cases m <;> simp only [action] at done <;> split at done <;> cases Option.some.inj done
  · exact len
  · have dst : i.dest.toNat+i.count ≤ xs.size := len.symm ▸ reached.2.2
    have bound : i.dest.toNat ≤ xs.size := by omega
    simp [Effect.apply,size src bound,len]; omega
  · exact len
  · have bound : i.storage.len ≤ xs.size := by omega
    simp [Effect.apply,size src bound,len]

end Vive.C.Resources.Transfer
