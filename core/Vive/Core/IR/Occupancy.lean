-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Lemmas

/-! A frame occupancy is the set of occupied slot indices. Narrow masks
    and shared word chunks are representations of the same indexed
    Boolean update, including the erasure of an empty chunk. -/
namespace Vive.Core.Occupancy

/-- One small frame fits in a word. Larger frames share their unchanged
    machine-word chunks across control-flow edges and point queries. -/
inductive Storage where
  | narrow (bits : Nat)
  | wide (words : Std.TreeMap Nat UInt64)

def Storage.contains : Storage → Nat → Bool
  | .narrow bits, i => bits.testBit i
  | .wide words, i => ((words.getD (i/64) 0) &&& (1 <<< (i%64).toUInt64)) != 0

def Storage.set (slots : Storage) (i : Nat) (present : Bool) : Storage :=
  if slots.contains i == present then slots else match slots with
    | .narrow bits => .narrow (bits ^^^ (1 <<< i))
    | .wide words =>
      let atWord := i/64
      let bits := words.getD atWord 0 ^^^ (1 <<< (i%64).toUInt64)
      .wide (if bits == 0 then words.erase atWord else words.insert atWord bits)

def Storage.mask : Storage → Nat
  | .narrow n => n
  | .wide words => words.foldl (fun n i w => n ||| (w.toNat <<< (64*i))) 0

namespace Storage

private def bit (i : Nat) : UInt64 := 1 <<< (i%64).toUInt64

private theorem bit_nat (i : Nat) : (bit i).toNat = 2^(i%64) := by
  have bound : i % 64 < 64 := by omega
  have fits : i % 64 < 2 ^ 64 := by omega
  have pow : 2 ^ (i%64) < 2 ^ 64 := Nat.pow_lt_pow_of_lt (by decide) bound
  simp [bit,UInt64.toNat_shiftLeft,Nat.one_shiftLeft,Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt pow]

private theorem masked (x n : Nat) : (x &&& 2^n) = if x.testBit n then 2^n else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases same : n = i
  · subst i
    split <;> simp_all [Nat.testBit_two_pow]
  split <;> simp [Nat.testBit_two_pow,same]

private theorem read (x : UInt64) (i : Nat) : ((x &&& bit i) != 0) = x.toNat.testBit (i%64) := by
  have val := masked x.toNat (i%64)
  rw [← bit_nat,← UInt64.toNat_and] at val
  cases eq : x.toNat.testBit (i%64)
  · simp [eq] at val
    have z : x &&& bit i = 0 := UInt64.toNat_inj.mp val
    simp [z]
  rw [if_pos eq,bit_nat] at val
  exact bne_iff_ne.mpr (by intro z; rw [z] at val; exact Nat.ne_of_gt (Nat.pow_pos (by decide)) val.symm)

private abbrev Words := Std.TreeMap Nat UInt64

private def store (words : Words) (i : Nat) (x : UInt64) :=
  if x == 0 then words.erase i else words.insert i x

private theorem store_get (ws : Words) (i j : Nat) (x : UInt64) :
    (store ws i x).getD j 0 = if i = j then x else ws.getD j 0 := by
  unfold store
  split <;> simp_all [Std.TreeMap.getD_erase,Std.TreeMap.getD_insert]

private def toggle (s : Storage) (i : Nat) : Storage :=
  match s with
  | .narrow bits => .narrow (bits ^^^ (1 <<< i))
  | .wide words => .wide (store words (i/64) (words.getD (i/64) 0 ^^^ bit i))

private theorem read_wide (ws : Words) (i : Nat) :
    (wide ws).contains i = (ws.getD (i/64) 0).toNat.testBit (i%64) := read _ _

private theorem flipped (s : Storage) (i j : Nat) :
    (toggle s i).contains j = (s.contains j ^^ decide (i=j)) := by
  cases s with
  | narrow b => simp [toggle,contains,Nat.one_shiftLeft,Nat.testBit_two_pow]
  | wide ws =>
    rw [toggle,read_wide,store_get,read_wide]
    by_cases word : i/64 = j/64
    · have offset : i % 64 = j % 64 ↔ i = j := by omega
      simp [word,UInt64.toNat_xor,bit_nat,Nat.testBit_two_pow,offset]
    have diff : i ≠ j := by omega
    simp [word,diff]

@[simp] theorem contains_set (s : Storage) (i j : Nat) (value : Bool) :
    (s.set i value).contains j = if i = j then value else s.contains j := by
  change (if s.contains i == value then s else toggle s i).contains j = _
  by_cases eq : i = j
  · subst j
    cases value <;> cases h : s.contains i <;> simp [h,flipped]
  split <;> simp [eq,flipped]

@[simp] theorem empty_narrow (i : Nat) : (narrow 0).contains i = false := by simp [contains]

@[simp] theorem empty_wide (i : Nat) : (wide {}).contains i = false := by simp [read_wide]

private theorem chunk (x : UInt64) (k i : Nat) :
    (x.toNat <<< (64*k)).testBit i ↔ k = i/64 ∧ x.toNat.testBit (i%64) := by
  rw [Nat.testBit_shiftLeft]
  rcases Nat.lt_trichotomy k (i/64) with left|same|right
  · have large : 64 ≤ i - 64*k := by omega
    have lt := Nat.lt_of_lt_of_le (UInt64.toNat_lt x) (Nat.pow_le_pow_right (by decide) large)
    simp [Nat.testBit_lt_two_pow lt,Nat.ne_of_lt left]
  · have offset : i - 64*k = i%64 := by omega
    have start : 64*k ≤ i := by omega
    rw [offset]
    rw [same] at start
    simp [start,same]
  · have before : ¬i ≥ 64*k := by omega
    simp [before,Nat.ne_of_gt right]

private def merge (n : Nat) (v : Nat × UInt64) := n ||| (v.2.toNat <<< (64*v.1))

private theorem chunks (ws : List (Nat × UInt64)) (start i : Nat) :
    (ws.foldl merge start).testBit i ↔ start.testBit i ∨ ∃ w, (i/64,w) ∈ ws ∧ w.toNat.testBit (i%64) := by
  induction ws generalizing start with
  | nil => simp
  | cons pair ws ih =>
    obtain ⟨k,w⟩ := pair
    rw [List.foldl_cons,ih]
    simp only [merge,Nat.testBit_or,Bool.or_eq_true,chunk,List.mem_cons,Prod.mk.injEq]
    by_cases same : k = i/64
    · simp [same,or_and_right,exists_or,or_assoc]
    · simp [same,Ne.symm same]

/-- Exposing a packed mask preserves each live-slot bit, including
    spread-out chunks above the native word width. -/
@[simp] theorem mask_contains (s : Storage) (i : Nat) : s.mask.testBit i = s.contains i := by
  cases s with
  | narrow => rfl
  | wide ws =>
    rw [mask,Std.TreeMap.foldl_eq_foldl_toList,read_wide,Std.TreeMap.getD_eq_getD_getElem?]
    apply Bool.eq_iff_iff.mpr
    change (ws.toList.foldl merge 0).testBit i ↔ _
    rw [chunks]
    simp only [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    cases ws[i/64]? <;> simp

private theorem reads (eq : a.mask = b.mask) (i : Nat) : contains a i = contains b i := by
  rw [←mask_contains,←mask_contains,eq]

private theorem writes (eq : a.mask = b.mask) (i : Nat) (v : Bool) : (set a i v).mask = (set b i v).mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [mask_contains,contains_set,reads eq j]

end Storage
end Vive.Core.Occupancy

namespace Vive.Core

/-- The logical value of a frame mask. The quotient and its proofs
    erase, leaving the chosen representation for indexed operations. -/
def Occupancy := Quot (fun x y : Occupancy.Storage => x.mask = y.mask)

namespace Occupancy

@[inline] def narrow (bits : Nat) : Occupancy := Quot.mk _ (.narrow bits)
@[inline] def wide (words : Std.TreeMap Nat UInt64) : Occupancy := Quot.mk _ (.wide words)

instance : Inhabited Occupancy := ⟨narrow 0⟩

@[inline] def mask (x : Occupancy) : Nat := Quot.lift Storage.mask (fun _ _ eq => eq) x

@[inline] def contains (x : Occupancy) (i : Nat) : Bool :=
  Quot.lift (fun s : Storage => s.contains i) (fun _ _ eq => Storage.reads eq i) x

@[inline] def set (x : Occupancy) (i : Nat) (v : Bool) : Occupancy :=
  Quot.lift (fun s : Storage => Quot.mk _ (s.set i v)) (fun _ _ eq => Quot.sound (Storage.writes eq i v)) x

instance : Repr Occupancy := ⟨fun occ n => reprPrec occ.mask n⟩

@[simp] theorem contains_set (s : Occupancy) (i j : Nat) (value : Bool) :
    (s.set i value).contains j = if i = j then value else s.contains j :=
  Quot.inductionOn s (fun t => Storage.contains_set t i j value)

@[simp] theorem mask_contains (s : Occupancy) (i : Nat) : s.mask.testBit i = s.contains i :=
  Quot.inductionOn s (fun t => Storage.mask_contains t i)

@[simp] theorem mask_narrow (bits : Nat) : (narrow bits).mask = bits := rfl

@[simp] theorem contains_narrow (bits i : Nat) : (narrow bits).contains i = bits.testBit i := rfl

@[simp] theorem empty_narrow (i : Nat) : (narrow 0).contains i = false := Storage.empty_narrow i

@[simp] theorem empty_wide (i : Nat) : (wide {}).contains i = false := Storage.empty_wide i

theorem contains_wide (ws : Std.TreeMap Nat UInt64) (i : Nat) :
    (wide ws).contains i = (ws.getD (i/64) 0).toNat.testBit (i%64) := Storage.read_wide ws i

theorem eq_of_mask {x y : Occupancy} (same : x.mask = y.mask) : x = y := by
  induction x using Quot.inductionOn
  induction y using Quot.inductionOn
  exact Quot.sound same

@[simp] theorem narrow_mask (s : Occupancy) : narrow s.mask = s := eq_of_mask rfl

theorem unpacked (xs : Array Occupancy) : (xs.map mask).map narrow = xs := by
  rw [Array.map_map,show narrow ∘ mask = id from funext narrow_mask,Array.map_id]

end Occupancy
end Vive.Core
