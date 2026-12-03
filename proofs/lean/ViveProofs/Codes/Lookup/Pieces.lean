-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Word

namespace ViveProofs.Codes.Lookup

def stride (size : Nat) := min 8 (size-8)

/-- Full big-endian words, with the last one ending at the final byte.
    A short name occupies one word. -/
def pieces (xs : List UInt8) : List UInt64 :=
  if xs.length = 0 then []
  else if xs.length ≤ 8 then [word xs]
  else word (xs.take 8) :: pieces (xs.drop (stride xs.length))
termination_by xs.length
decreasing_by simp [stride]; omega

theorem pieces_length (xs : List UInt8) : (pieces xs).length = (xs.length+7)/8 := by
  induction xs using pieces.induct with
  | case1 xs empty => rw [pieces,if_pos empty]; simp [empty]
  | case2 xs filled short => rw [pieces,if_neg filled,if_pos short]; simp; omega
  | case3 xs filled long ih =>
    rw [pieces,if_neg filled,if_neg long,List.length_cons,ih]
    simp only [List.length_drop,stride]
    omega

def block (xs : List UInt8) (k : Nat) := (xs.drop (min (8*k) (xs.length-8))).take 8

private theorem next_block (xs : List UInt8) (long : 8 < xs.length) (i : Nat) :
    block (xs.drop (stride xs.length)) i = block xs (i+1) := by
  unfold block
  rw [List.length_drop, List.drop_drop]
  have eq : stride xs.length + min (8*i) (xs.length-stride xs.length-8) =
      min (8*(i+1)) (xs.length-8) := by unfold stride; omega
  rw [eq]

/-- Indexing agrees with the generator's offsets `min (8*k) (n-8)`. -/
theorem at_block (xs : List UInt8) (bound : k < (xs.length+7)/8) :
    (pieces xs)[k]? = some (word (block xs k)) := by
  induction xs using pieces.induct generalizing k with
  | case1 xs empty => omega
  | case2 xs filled short =>
    have first : k = 0 := by omega
    rw [pieces,if_neg filled,if_pos short,first]
    simp [block,List.take_of_length_le short]
  | case3 xs filled long ih =>
    rw [pieces,if_neg filled,if_neg long]
    cases k with
    | zero => simp [block]
    | succ n =>
      rw [List.getElem?_cons_succ, ←next_block xs (by omega)]
      apply ih
      simp only [List.length_drop,stride]
      omega

/-- A length and the possibly overlapping words determine all bytes.
    This permits a matching result only for an exact source spelling. -/
theorem pieces_iff {xs ys : List UInt8} (size : xs.length = ys.length) :
    pieces xs = pieces ys ↔ xs = ys := by
  refine ⟨fun eq => ?_,congrArg pieces⟩
  induction xs using pieces.induct generalizing ys with
  | case1 xs empty =>
    have h : ys.length = 0 := size.symm.trans empty
    simp_all
  | case2 xs filled short =>
    rw [pieces.eq_1 xs,pieces.eq_1 ys] at eq
    simp only [←size,if_neg filled,if_pos short,List.cons.injEq,and_true] at eq
    exact (word_iff size short).mp eq
  | case3 xs filled long ih =>
    rw [pieces.eq_1 xs,pieces.eq_1 ys] at eq
    simp only [←size,if_neg filled,if_neg long,List.cons.injEq] at eq
    have first : xs.take 8 = ys.take 8 :=
      (word_iff (by simp [size]) (by simp; omega)).mp eq.1
    have last := ih (ys := ys.drop (stride xs.length)) (by simp [size]) eq.2
    have k := congrArg (List.take (stride xs.length)) first
    simp [List.take_take,stride] at k
    calc
      xs = xs.take (stride xs.length) ++ xs.drop (stride xs.length) := (List.take_append_drop ..).symm
      _ = ys.take (stride xs.length) ++ ys.drop (stride xs.length) := by
        rw [last]
        apply congrArg (fun p => p ++ _)
        exact k
      _ = ys := List.take_append_drop ..

end ViveProofs.Codes.Lookup
