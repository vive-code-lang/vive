-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Copies

/-! Index a nested interval first by its declaring event and
    then by the ordinal of the member and the relative offset
    of the physical declaration within that member. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Vive.Surface.Frame (StaticBlock ExpandedRow)
open Parser.Family.Output (Selection)

def base (f : α → List β) (xs : List α) (i : Nat) := ((xs.take i).flatMap f).length

private theorem split_ {xs : List α} {i : Nat} (f : α → List β) (h : xs[i]? = some x) :
    ∃ rest, xs.flatMap f = (xs.take i).flatMap f ++ (f x ++ rest) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons head tail ih =>
    cases i with
    | zero => cases h; exact ⟨tail.flatMap f,by simp⟩
    | succ j =>
      obtain ⟨rest,eq⟩ := ih (i:=j) h
      exact ⟨rest,by simp [eq]⟩

private theorem skip (xs ys : List α) (i : Nat) : (xs ++ ys).drop (xs.length+i) = ys.drop i := by
  simp [List.drop_append]

private theorem short (xs ys : List α) (valid : i+n ≤ xs.length) : slice (xs ++ ys) i n = slice xs i n := by
  unfold slice
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega)]

theorem portion {xs : List α} (f : α → List β) (h : xs[i]? = some x) (range_ : j+n ≤ (f x).length) :
    slice (xs.flatMap f) (base f xs i+j) n = slice (f x) j n := by
  obtain ⟨rest,eq⟩ := split_ f h
  rw [eq,base,slice,skip]
  exact short _ rest range_

theorem member_span (b : StaticBlock) (h : (parts b)[i]? = some p) :
    offset (parts b) i + p.source.length ≤ b.body.rows.size := by
  obtain ⟨_,eq⟩ := split_ Part.source h
  rw [parts_eq] at eq
  have z := congrArg List.length eq
  simp only [raw,List.length_map,List.length_append,Array.length_toList] at z
  unfold offset
  omega

theorem authored (b : StaticBlock) (h : (parts b)[i]? = some p) :
    slice (raw b) (offset (parts b) i) p.source.length = p.source := by
  have x := portion (j:=0) (n:=p.source.length) Part.source h (by simp)
  simpa [parts_eq,base,offset,slice] using x

theorem copy_span (s : Selection path b out) (h : (parts b)[i]? = some p) (live : j < b.family.rows.size) :
    j*Parser.Family.Output.width b+1 + offset (parts b) i + p.source.length ≤ out.length := by
  have span := member_span b h
  have len := Parser.Family.Output.Copies.size s
  simp only [List.length_zipIdx,Array.length_toList] at len
  have lo := Nat.mul_le_mul_right (Parser.Family.Output.width b) (Nat.succ_le_of_lt live)
  rw [Nat.succ_mul] at lo
  have space : b.body.rows.size+2 = Parser.Family.Output.width b := rfl
  omega

theorem picked_append (s : Selection path b out) (h : (parts b)[i]? = some p) (live : j < b.family.rows.size) :
    picked b (out ++ tail) j (offset (parts b) i) p.source.length =
      picked b out j (offset (parts b) i) p.source.length :=
  short out tail (copy_span s h live)

end ViveProofs.CoreSyntax.Composition.Template
