-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Compiler.Package.MaskDeltas

/-- A mask change lists the nonzero 64-bit words of its XOR with the previous mask. -/
abbrev Change := List (Nat × Nat)

private def split (n : Nat) : Change :=
  if h : n = 0 then []
  else if n < UInt64.size then [(0, n)]
  else
    let i := n.log2 / 64
    let base := 2 ^ (i * 64)
    (i, n >>> (i * 64)) :: split (n % base)
termination_by n
decreasing_by
  exact Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.two_pow_pos _))
    ((Nat.le_log2 h).mp (Nat.div_mul_le_self _ _))

private def join (words : Change) : Nat :=
  words.foldr (fun (i, w) rest => rest + (w <<< (i * 64))) 0

private theorem join_split (n : Nat) : join (split n) = n := by
  fun_induction split n with
  | case1 => rw [split, dif_pos rfl]; rfl
  | case2 n h small =>
    rw [split, dif_neg h, if_pos small]
    simp [join]
  | case3 n h large i base ih =>
    rw [split, dif_neg h, if_neg large]
    change join (split (n % base)) + ((n >>> (i * 64)) <<< (i * 64)) = n
    rw [ih, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm (n / base) base, Nat.mod_add_div]

/-- A repeated mask uses an empty row. Reading it can share the previous mask. -/
private def delta (prev next : Nat) : Change :=
  if prev = next then [] else split (prev ^^^ next)

private def replay (prev : Nat) : Change → Nat
  | [] => prev
  | words => prev ^^^ join words

private theorem replay_delta (prev next : Nat) : replay prev (delta prev next) = next := by
  have addWords (words : Change) : replay prev words = prev ^^^ join words := by
    cases words <;> simp [replay, join]
  rw [delta]
  split
  · assumption
  · simp [addWords, join_split, ← Nat.xor_assoc]

private def emit (state : Nat × Array Change) (next : Nat) :=
  (next, state.2.push (delta state.1 next))

def encode (xs : Array Nat) : Array Change :=
  (xs.foldl emit (0, Array.emptyWithCapacity xs.size)).2

private def advance (state : Nat × Array Nat) (words : Change) :=
  let next := replay state.1 words
  (next, state.2.push next)

def decode (xs : Array Change) : Array Nat :=
  (xs.foldl advance (0, Array.emptyWithCapacity xs.size)).2

/-- At every prefix the writer and the reader end on the same mask. -/
private theorem roundtrip (xs : List Nat) (prev : Nat) (wire : Array Change) (out : Array Nat)
    (ready : wire.foldl advance (0, #[]) = (prev, out)) :
    ((xs.foldl emit (prev, wire)).2.foldl advance (0, #[])).2.toList = out.toList ++ xs := by
  induction xs generalizing prev wire out with
  | nil => simp [ready]
  | cons x xs ih =>
    have step : (wire.push (delta prev x)).foldl advance (0, #[]) = (x, out.push x) := by
      rw [← Array.foldl_toList] at ready ⊢
      rw [Array.push_toList, List.foldl_append, ready]
      simp [advance, replay_delta]
    simpa [emit, List.append_assoc] using ih _ _ _ step

theorem decode_encode (xs : Array Nat) : decode (encode xs) = xs := by
  apply Array.ext'
  simpa [encode, decode, Array.emptyWithCapacity] using roundtrip xs.toList 0 #[] #[] rfl

end Vive.Compiler.Package.MaskDeltas
