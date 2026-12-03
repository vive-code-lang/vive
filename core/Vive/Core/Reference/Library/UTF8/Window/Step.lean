-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Check

/-! The inner loop chooses a scalar, a leading ASCII run, or
    four complete pairs. Each successful step carries a proof
    that the consumed bytes form whole scalars. -/
namespace Vive.Core.Reference.Library.UTF8.Window

open Adapter
def asciiCount := (Formula.zeros .high (data &&& .lit Bytes.Lanes.high)) >>> 3
def asciiMove : Tree Move :=
  .branch (lt left asciiCount) (.leaf (.skip left)) (.leaf (.skip asciiCount))
def double := trail 2 128 191
def checkPair : Tree Move :=
  .branch (eq left (imm 8))
    (.branch (eq (data &&& .lit Pairs.groups) (.lit Pairs.pattern))
      (.branch (eq (((data &&& .lit Pairs.payload) - .lit Pairs.one) &&& .lit Pairs.marker) 0) (.leaf .full) double) double) double
def long := Diagram.branch (le leading (imm 244))
  (.branch (lt leading (imm 240)) triple quadruple) (malformed 1)
def body : Tree Move := .branch (eq left (imm 0)) (.leaf .done)
  (.branch (lt leading (imm 128)) asciiMove (.branch (lt leading (imm 194)) (malformed 1)
    (.branch (lt leading (imm 224)) checkPair long)))

private theorem count (x : Current) : (val x asciiCount).toNat = ASCII.size x.w :=
  Endian.shifting (n := 3) (by decide) (Vive.BitEnd.high.count (Mask.highs x.w))
private theorem asciiPath (x : Current) (pos : 0<x.left) (a : head x.f<128) : Sound x (read x asciiMove) := by
  obtain ⟨nz,clean⟩ := ASCII.skip (w := x.w) a pos
  have ok : Clean x.f (min x.left (ASCII.size x.w)) := clean
  simp only [asciiMove,branch,lt_,remaining,count,leaf]
  by_cases h : x.left < ASCII.size x.w
  · rw [Nat.min_eq_left (Nat.le_of_lt h)] at ok
    simp [h,Sound,remaining,pos,ok]
  · rw [Nat.min_eq_right (Nat.le_of_not_gt h)] at ok nz
    simp [h,Sound,count,nz,ok,Nat.le_of_not_gt h]

private theorem doublePath (x : Current) (pos : 0<x.left) (lo : 194≤head x.f) (hi : head x.f<224) :
    Sound x (read x double) := by
  refine validatedTrail x pos (.inr ⟨lo,by omega⟩) ?_ ?_ ?_
  · simp [width,hi,show ¬head x.f<128 by omega]
  · simp [low,show head x.f≠240 by omega,show head x.f≠224 by omega]
  · simp [high,show head x.f≠244 by omega,show head x.f≠237 by omega]

private theorem pair (x : Current) : read x checkPair = if x.left=8 ∧ Pairs.accepts x.w then .full else read x double := by
  simp only [checkPair,branch,leaf]
  have eight : truth x (eq left (imm 8)) ↔ x.left=8 := by rw [eq_,remaining,nat x (by decide)]
  simp only [eight]
  change (if x.left=8 then
    if (x.w &&& Pairs.groups) == Pairs.pattern then
      if (Pairs.step x.w &&& Pairs.marker) == 0 then Move.full else read x double
    else read x double
    else read x double) = _
  simp only [Pairs.accepts,beq_iff_eq]
  split <;> simp_all
  split <;> simp_all

private theorem two (x : Current) (pos : 0<x.left) (lo : 194≤head x.f) (hi : head x.f<224) :
    Sound x (read x checkPair) := by
  rw [pair]; split
  · rename_i yes
    exact ⟨yes.1,success.mp (congrArg Verdict.error (Pairs.correct yes.2))⟩
  · exact doublePath x pos lo hi

private theorem litLt (x : Current) (h : n<2^64) : truth x (lt leading (imm n)) ↔ head x.f<n := by rw [lt_,header,nat x h]
private theorem litLe (x : Current) (h : n<2^64) : truth x (le leading (imm n)) ↔ head x.f≤n := by rw [le_,header,nat x h]

private theorem larger (x : Current) (pos : 0<x.left) (h : 224≤head x.f) : Sound x (read x long) := by
  simp only [long,branch,litLt x (n := 240) (by decide),litLe x (n := 244) (by decide)]
  split
  · split
    · exact three x pos h (by assumption)
    · exact four x pos (by omega) (by assumption)
  · exact refused x pos (by unfold lead; omega)

theorem step (x : Current) : Sound x (read x body) := by
  simp only [body,branch,eq_,remaining,nat x (n := 0) (by decide),litLt x (n := 128) (by decide),
    litLt x (n := 194) (by decide),litLt x (n := 224) (by decide),leaf]
  split
  · assumption
  have pos : 0<x.left := by omega
  split
  · exact asciiPath x pos (by assumption)
  split
  · exact refused x pos (by unfold lead; omega)
  split
  · exact two x pos (by omega) (by assumption)
  · exact larger x pos (by omega)

end Vive.Core.Reference.Library.UTF8.Window
