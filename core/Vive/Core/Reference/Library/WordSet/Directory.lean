-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Hash

/-! The metadata owner holds two directory heads per sparse
    slot, followed by one next link per slot. The free list has
    a separate head in the set record. -/
namespace Vive.Core.Reference.Library.WordSet

def limit : Nat := (2^64-1)/3
def dirs (c : Nat) := c+c
def words (c : Nat) := dirs c+c
def mask (c : Nat) := (dirs c).toUInt64-1
def bucket (c : Nat) (w : UInt64) := (hash w &&& mask c).toNat
theorem fits (h : c≤limit) : words c < 2^64 := by unfold limit at h; unfold words dirs; omega
theorem dir_fit (h : c≤limit) : dirs c < 2^64 := by have := fits h; unfold words at this; omega
theorem cap_fit (h : c≤limit) : c < 2^64 := by have := fits h; unfold words at this; omega
theorem bucket_lt (h : c≤limit) (pos : 0<c) (w : UInt64) : bucket c w < dirs c := by
  have nz : 0<dirs c := by unfold dirs; omega
  have le := UInt64.le_iff_toNat_le.mp (show hash w &&& mask c ≤ mask c from UInt64.and_le_right)
  have n := UInt64.toNat_ofNat_of_lt' (dir_fit h)
  unfold mask at le
  have ok : 1 ≤ (dirs c).toUInt64 := UInt64.le_iff_toNat_le.mpr (by rw [n]; exact nz)
  have lt : (mask c).toNat < dirs c := by rw [mask,UInt64.toNat_sub_of_le _ _ ok,n,UInt64.toNat_one]; omega
  exact Nat.lt_of_le_of_lt le lt
theorem bucket_fit (c : Nat) (w : UInt64) : bucket c w < 2^64 := UInt64.toNat_lt _
@[simp] theorem bucket_word (c : Nat) (w : UInt64) : (bucket c w).toUInt64 = hash w &&& mask c := UInt64.ofNat_toNat

abbrev Root := Option Nat
inductive Addr where | head (r : Root) | link (i : Nat) deriving DecidableEq
def vacant : Addr := .head none
def start (b : Nat) : Addr := .head (some b)
def home (cap : Nat) (k : UInt64) := start (bucket cap k)
def Addr.offset (cap : Nat) : Addr → Nat
  | .head none => words cap
  | .head (some b) => b
  | .link i => dirs cap+i
def Addr.backed (cap : Nat) : Addr → Prop
  | .head none => False
  | .head (some b) => b<dirs cap
  | .link i => i<cap
def addr (cap pos : Nat) := if pos < dirs cap then start pos else Addr.link (pos-dirs cap)
theorem Addr.index {p : Addr} (h : p.backed cap) : p.offset cap < words cap := by
  cases p with
  | head b => cases b <;> simp [backed,offset,words] at *; omega
  | link i => simp [backed,offset,words] at *; omega
theorem located {p : Addr} (h : p.backed cap) : addr cap (p.offset cap) = p := by
  cases p with
  | head b => cases b <;> simp [Addr.backed,Addr.offset,addr,start] at *; assumption
  | link i => simp [addr,Addr.offset,show ¬dirs cap+i<dirs cap by omega,Nat.add_sub_cancel_left]
theorem addressed (cap pos : Nat) : (addr cap pos).offset cap=pos := by
  unfold addr; split <;> simp [start,Addr.offset]; omega

abbrev Links := Addr → UInt64
def write (l : Links) (p : Addr) (v : UInt64) : Links := fun a => if a=p then v else l a
@[simp] theorem same (l : Links) (p v) : write l p v p=v := if_pos rfl
@[simp] theorem other (l : Links) (ne : p≠q) (v) : write l q v p=l p := if_neg ne

structure Directory where
  cap : Nat
  id : Nat
  links : Links
namespace Directory
def cells (d : Directory) := Array.ofFn (fun i : Fin (words d.cap) => d.links (addr d.cap i))
def owner (d : Directory) := Value.owner d.id d.cells
def set (d : Directory) (p : Addr) (v : UInt64) := {d with links := write d.links p v}
def blank (cap id : Nat) : Directory := ⟨cap,id,fun _ => 0⟩
@[simp] theorem size (d : Directory) : d.cells.size=words d.cap := Array.size_ofFn
theorem read (d : Directory) (p : Addr) (h : p.backed d.cap) : d.cells[p.offset d.cap]? = some (d.links p) := by
  rw [getElem?_pos _ _ (by rw [size]; exact p.index h)]
  simp [cells,located h]
theorem fresh (c id : Nat) : (blank c id).cells=Array.replicate (words c) 0 := by
  apply Array.ext
  · simp [blank]
  · intros; simp [cells,blank]
theorem free (d : Directory) (v : UInt64) : (d.set vacant v).owner=d.owner := by
  have inex (i : Nat) : addr d.cap i ≠ vacant := by unfold addr; split <;> simp [start,vacant]
  simp only [owner,cells,set]
  congr 2
  funext j
  exact other _ (inex _) _
end Directory

end Vive.Core.Reference.Library.WordSet
