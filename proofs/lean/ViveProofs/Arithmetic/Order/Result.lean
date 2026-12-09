-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Query
import ViveProofs.Arithmetic.Conversion.Library

/-!
# The numerical result of the selected IEEE order library

Comparisons read two word carriers. A sort key ranks one encoding.
The symbolic reader resolves the shared key calls in the actual
selected graph. `comparison_law` identifies the result with the
exact numerical relation or extremum on the extracted inputs.
`comparison_result` gives the successful, memory-preserving
Reference execution on every pair of words.
-/

namespace ViveProofs.Arithmetic.Order

open Vive.IEEE (Precision)
open Conversion (File PairLaw Delivered pair)

abbrev compareKey := Vive.Compiler.Correspondence.Conversion.Order.compareKey

def keyInputs (x : UInt64 × UInt64 × UInt64) := #v[x.1,x.2.1,x.2.2]

/-- Extract the low encoding bits. The sentinel and zero policy use the complete words. -/
def comparisonKey (p : Precision) (x : UInt64 × UInt64 × UInt64) :=
  key p (decide (x.2.2.toNat ≠ 0)) (operand p x.1) x.2.1.toNat

theorem compareKey_law (p : Precision) : Conversion.Law (compareKey p) keyInputs (comparisonKey p) := by
  refine ⟨rfl, rfl, fun x => ⟨_, rfl, ?_⟩⟩
  apply compare_key (Floating.unpack_valid ..) (source_eval p (.input 0))

abbrev comparison := Vive.Compiler.Correspondence.Conversion.Order.schema

theorem comparison_law (p : Precision) (op : Operation) : PairLaw (comparison p op) (output p op) := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨x,y⟩
  cases op <;> refine ⟨_, rfl, ?_⟩ <;>
    exact formula_eval _ (Floating.unpack_valid ..) (Floating.unpack_valid ..)
      (source_eval p (.input 0)) (source_eval p (.input 1))

theorem comparison_result (cert : File files name (comparison p op)) (x y : UInt64) :
    Delivered cert.translation.selected.graph cert.proc policy mem (extra+cert.spec.program.fuel)
      (pair (x,y)) (output p op x y) :=
  cert.delivers (comparison_law p op) (x,y)

abbrev sortKey := Vive.Compiler.Correspondence.Conversion.Order.sortKey

/-- Each raw encoding has its own unsigned rank, including all NaNs. -/
def rank (p : Precision) (x : UInt64) := index p true (operand p x)

theorem rank_law (p : Precision) : Conversion.WordLaw (sortKey p) (rank p) := by
  refine ⟨rfl, rfl, fun x => ⟨_, rfl, ?_⟩⟩
  apply rank_eval (Floating.unpack_valid ..) (source_eval p (.input 0))

theorem rank_result (cert : File files name (sortKey p)) (x : UInt64) :
    Conversion.Returned cert.translation.selected.graph cert.proc policy mem
      (extra+cert.spec.program.fuel) x (rank p x) :=
  cert.returns (rank_law p) x

open Floating (encoding signWeight magnitude)

theorem rank_bits (p : Precision) (x : UInt64) :
    rank p x = let bits := x.toNat % 2^p.width
      if bits < signWeight p then signWeight p + bits else ceiling p - bits := by
  let v := operand p x
  have h : Floating.Valid p v := Floating.unpack_valid ..
  have bits : x.toNat % 2^p.width = encoding p v := by
    rw [← Floating.encoded_nat h, show v = Floating.unpack p (Floating.input p x) from rfl, Floating.encode_unpack]
    rfl
  change index p true v = _
  rw [bits]
  simp only [sign_test h]
  simp only [whole, index, ceiling, double_width]
  cases v.negative <;> simp <;> omega

theorem rank_bound (p : Precision) (x : UInt64) : rank p x < 2^p.width := by
  simp only [rank_bits, ceiling]
  have width := double_width p
  have pos := Nat.two_pow_pos p.width
  split <;> omega

abbrev fromSortKey := Vive.Compiler.Correspondence.Conversion.Order.fromSortKey

def unrank (p : Precision) (x : UInt64) :=
  let n := x.toNat % 2^p.width
  if n < signWeight p then ceiling p - n else n - signWeight p

theorem unrank_bound (p : Precision) (x : UInt64) : unrank p x < 2^p.width := by
  have small := Nat.mod_lt x.toNat (Nat.two_pow_pos p.width)
  simp only [unrank, ceiling]
  split <;> omega

theorem unrank_law (p : Precision) : Conversion.WordLaw (fromSortKey p) (unrank p) := by
  refine ⟨rfl, rfl, fun x => ⟨_, rfl, ?_⟩⟩
  apply unrank_eval p (.input 0)

theorem unrank_result (cert : File files name (fromSortKey p)) (x : UInt64) :
    Conversion.Returned cert.translation.selected.graph cert.proc policy mem
      (extra+cert.spec.program.fuel) x (unrank p x) :=
  cert.returns (unrank_law p) x

private theorem word_bits {p : Precision} (h : n < 2^p.width) : n.toUInt64.toNat % 2^p.width = n := by
  have fit : n < 2^64 := Nat.lt_of_lt_of_le h (by cases p <;> decide)
  rw [show n.toUInt64.toNat = n from Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt h]

theorem unrank_rank (p : Precision) (x : UInt64) :
    unrank p (rank p x).toUInt64 = x.toNat % 2^p.width := by
  rw [unrank, word_bits (rank_bound p x)]
  simp only [rank_bits, ceiling]
  have width := double_width p
  have small := Nat.mod_lt x.toNat (Nat.two_pow_pos p.width)
  split <;> split <;> omega

theorem rank_unrank (p : Precision) (x : UInt64) :
    rank p (unrank p x).toUInt64 = x.toNat % 2^p.width := by
  rw [rank_bits, word_bits (unrank_bound p x)]
  simp only [unrank, ceiling]
  have width := double_width p
  have small := Nat.mod_lt x.toNat (Nat.two_pow_pos p.width)
  split <;> split <;> omega

theorem rank_range (p : Precision) (n : Nat) : (∃ x, rank p x = n) ↔ n < 2^p.width := by
  constructor
  · rintro ⟨x, rfl⟩
    exact rank_bound p x
  intro h
  exact ⟨_, (rank_unrank p n.toUInt64).trans (word_bits h)⟩

theorem rank_eq (p : Precision) (x y : UInt64) :
    rank p x = rank p y ↔ x.toNat % 2^p.width = y.toNat % 2^p.width := by
  constructor
  · intro h
    simpa only [unrank_rank] using congrArg (fun n : Nat => unrank p n.toUInt64) h
  · intro h
    simp only [rank_bits, h]

theorem rank_numbers (x y : UInt64) (hx : ¬nan p (operand p x)) (hy : ¬nan p (operand p y)) :
    rank p x < rank p y ↔ Earlier p (operand p x) (operand p y) :=
  extrema_lt (Floating.unpack_valid ..) (Floating.unpack_valid ..) hx hy

theorem rank_zeros (p : Precision) : rank p (signWeight p).toUInt64 + 1 = rank p 0 := by
  cases p <;> decide

theorem rank_nan (x y : UInt64) (hx : nan p (operand p x)) (hy : ¬nan p (operand p y)) :
    if (operand p x).negative then rank p x < rank p y else rank p y < rank p x := by
  have a : Floating.Valid p (operand p x) := Floating.unpack_valid ..
  have b : Floating.Valid p (operand p y) := Floating.unpack_valid ..
  have hi := (nan_test a).mpr hx
  have lo := mt (nan_test b).mp hy
  have bound := magnitude_lt a
  unfold rank index
  cases (operand p x).negative <;> cases (operand p y).negative <;> simp <;> omega

end ViveProofs.Arithmetic.Order
