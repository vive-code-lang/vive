-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan

/-! Share positions when many tokens read the same UTF-8 line. -/
namespace Vive.Surface.Frame

private theorem step_add (s : Substring) (n m : Nat) (p : String.Pos) :
    s.nextn (n+m) p = s.nextn m (s.nextn n p) := by
  induction n generalizing p with
  | zero => simp [Substring.nextn]
  | succ i ih => rw [Nat.succ_add, Substring.nextn, Substring.nextn, ih]

private abbrev stride := 8
private abbrev shortPrefix := 64

private def positions (s : Substring) : Nat → Array String.Pos → String.Pos → Array String.Pos
  | 0,out,_ => out
  | n+1,out,p => positions s n (out.push p) (s.nextn stride p)

private def Aligned (s : Substring) (out : Array String.Pos) :=
  ∀ i p, out[i]? = some p → p = s.nextn (stride*i) 0

private theorem positions_ok (n : Nat) (h : Aligned s out) (at_ : p = s.nextn (stride*out.size) 0) :
    Aligned s (positions s n out p) := by
  induction n generalizing out p with
  | zero => exact h
  | succ n ih =>
    rw [positions]
    apply ih
    · intro i q eq
      by_cases end_ : i = out.size
      · subst i
        simpa [at_] using eq.symm
      · exact h i q (by simpa [Array.getElem?_push, end_] using eq)
    · rw [at_, Array.size_push, Nat.mul_add, Nat.mul_one, step_add]

private def seek (s : Substring) (index : Array String.Pos) (first : Nat) : Substring :=
  match index[first/stride]? with
  | none => s.drop first
  | some p => {s with startPos := s.startPos + s.nextn (first%stride) p}

private theorem seek_eq (h : Aligned s index) : seek s index = s.drop := by
  funext first
  unfold seek
  split
  · rfl
  · rename_i p hit
    rw [h _ p hit, ←step_add, Nat.div_add_mod]
    rfl

/-- Record every eighth character on long UTF-8 lines. -/
abbrev SourcePositions (text : String) := Option (Thunk {start : Nat → Substring // start = text.toSubstring.drop})

def SourcePositions.build (text : String) : SourcePositions text :=
  if text.length < shortPrefix || text.utf8ByteSize == text.length then none else
    some (Thunk.mk fun _ =>
      let s := text.toSubstring
      let count := text.length/stride+1
      let index := positions s count (Array.mkEmpty count) 0
      ⟨seek s index,seek_eq (positions_ok _ (by change Aligned s #[]; simp [Aligned]) rfl)⟩)

abbrev SourcePositions.suffix (_ : SourcePositions text) (first : Nat) : Substring :=
  text.toSubstring.drop first

@[inline] private def cachedSuffix (cache : SourcePositions text) (first : Nat) : Substring :=
  match cache with
  -- An early operand can precede a long byte literal. Avoid walking
  -- its contents when every requested offset is near the start.
  | some c => if first < shortPrefix then text.toSubstring.drop first else c.get.val first
  | none => text.toSubstring.drop first

@[csimp] private theorem suffix_eq : @SourcePositions.suffix = @cachedSuffix := by
  funext text cache first
  cases cache with
  | none => rfl
  | some c => simp [cachedSuffix, SourcePositions.suffix, c.get.property]

/-- Read a character range without first copying the suffix. -/
@[inline] def sourceSlice (text : String) (first width : Nat) (cache : SourcePositions text := none) :=
  ((cache.suffix first).take width).toString

end Vive.Surface.Frame
