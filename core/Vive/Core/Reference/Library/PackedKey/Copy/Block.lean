-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Model

namespace Vive.Core.Reference.Library.PackedKey.Copy.Input
open Bytes.Lanes
variable (x : Input)

theorem sized : x.result.sized := by
  unfold Key.sized;rw [x.retained.1,x.retained.2.1];exact x.destSized

theorem padded (source : x.src.padded) (dest : x.dest.padded) : x.result.padded := by
  intro j lo hi
  rw [x.retained.1] at hi
  rw [x.retained.2.1] at lo
  by_cases ok : x.valid
  · have end_:=ok.2
    unfold dstEnd at end_
    rw [x.completed ok,contents]
    by_cases copied : x.at_≤j ∧ j<x.at_+x.extra
    · rw [if_pos copied]
      have more : x.extend := by
        by_cases h : x.extend
        · exact h
        · have:=x.coverage.2.2 h;omega
      have sz:=x.sizes.1
      have num : x.extra=x.head+8*(x.complete+1) := by rw [extra,groups,tail,if_pos more,if_pos more,Nat.add_zero]
      obtain ⟨nz,aligned,src,_⟩ := more
      apply source
      · unfold srcEnd at src;omega
      · rw [x.srcSized];unfold srcEnd read residue complete rest extent at *;omega
    · rw [if_neg copied];exact dest j lo hi
  · rw [result,if_neg ok];exact dest j lo hi

def left (i : Nat) := x.src.data.cells[x.cell i]!
def amount := x.read%8
theorem width : x.amount<8 := Nat.mod_lt _ (by decide)
theorem moved (i : Nat) : x.middle i=if x.amount=0 then x.left i else Span.merge (x.left i) (x.left (i+1)) x.amount := by
  unfold middle Span.read
  dsimp only
  rw [show (x.read+8*i)%8=x.amount by unfold amount;omega,show (x.read+8*i)/8=x.cell i by unfold cell;omega]
  by_cases eq : x.amount=0
  · simp [eq,left,forward,Endian.bits]
  · rw [if_pos (by have:=x.width;omega),if_neg eq];rfl
end Vive.Core.Reference.Library.PackedKey.Copy.Input
