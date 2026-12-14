-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ContentKey
import Vive.Core.Reference.Library.UTF8.Prefix.Words

/-! The byte query denotes big-endian words padded at the low end.
    Length participates in both structural equality and the digest. -/
namespace Vive.Core.Reference.Library.PackedKey
open Bytes.Lanes
abbrev Query := UTF8.Request
def extent (n : Nat) := (n+7)/8
theorem extent_split (n : Nat) : extent n=n/8+(if n%8=0 then 0 else 1) := by
  unfold extent;split <;> omega

namespace Query
def packet (r : Query) (i : Nat) := buffer (UTF8.next r.data (8*i)) (min (r.len-8*i) 8)
def words (r : Query) := (List.range (extent r.len)).map r.packet
@[simp] theorem count (r : Query) : r.words.length=extent r.len := by simp [words]

def key (r : Query) (id : Nat := 0) : Key :=
  ⟨⟨id,r.words.toArray,by
    have bound : r.len<UInt64.size := r.sized
    rw [List.size_toArray,count];unfold extent;omega⟩,r.len.toUInt64⟩

theorem get (r : Query) (ok : i<extent r.len) : r.words[i]?=some (r.packet i) := by
  simp [words,ok]

theorem byte (r : Query) (i : Nat) (inside : i<r.len) :
    bytes (r.packet (i/8)) (i%8)=r.data i := by
  unfold packet
  rw [load _ (Nat.min_le_right ..) (by omega)]
  unfold UTF8.next
  rw [show 8*(i/8)+i%8=i by omega]

def Equal (r s : Query) := r.len=s.len ∧ ∀ i<r.len,r.data i=s.data i

theorem Equal.packet {r s : Query} (h : Equal r s) (i : Nat) : r.packet i=s.packet i := by
  unfold Query.packet
  apply Bytes.Lanes.equal
  intro j lt
  rw [raw _ _ lt,raw _ _ lt,←h.1]
  split
  · exact h.2 _ (by omega)
  · rfl

theorem same (r s : Query) (a b : Nat) : ContentKey.same (r.key a) (s.key b) ↔ Equal r s := by
  change decide (r.len.toUInt64 :: r.words.toArray.toList = s.len.toUInt64 :: s.words.toArray.toList) = true ↔ _
  simp only [decide_eq_true_eq,List.cons.injEq,List.toList_toArray]
  constructor
  · rintro ⟨size,data⟩
    have len := congrArg UInt64.toNat size
    rw [UInt64.toNat_ofNat_of_lt' r.sized,UInt64.toNat_ofNat_of_lt' s.sized] at len
    change r.len=s.len at len
    refine ⟨len,fun i inside => ?_⟩
    have one : i/8<extent r.len := by unfold extent;omega
    have two : i/8<extent s.len := by rw [←len];exact one
    have e : r.words[i/8]?=s.words[i/8]? := by rw [data]
    rw [get r one,get s two] at e
    rw [←byte r i inside,←byte s i (by omega),Option.some.inj e]
  · intro h
    refine ⟨congrArg Nat.toUInt64 h.1,?_⟩
    unfold words
    rw [h.1,funext h.packet]

end Query
def Key.sized (k : Key) := k.data.cells.size=extent k.size.toNat
theorem Query.sizedKey (r : Query) (id : Nat) : (r.key id).sized := by
  unfold Key.sized Query.key
  simp only [List.size_toArray,Query.count,UInt64.toNat_ofNat_of_lt' r.sized]

end Vive.Core.Reference.Library.PackedKey
