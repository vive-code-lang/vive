-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Field
import ViveProofs.Text.Suffix
import ViveProofs.Text.Join

/-! An extent candidate has a nonempty receiver followed by .extent.
    Its qualified form contains exactly one dot. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields)
open Text (width)

def Ending (s : String) := ∃ n : String, n.toList ≠ [] ∧ s = n ++ "." ++ "extent"
def Owner (s name : String) := Ending s ∧ Pair s '.' name "extent"

private theorem size {s : String} (h : s.toList = cs ++ ".extent".toList) : s.utf8ByteSize = width cs + 7 := by
  change width s.toList = _
  rw [h,Text.width_append]
  rfl

private theorem suffix (n : String) : (n ++ "." ++ "extent").toList = n.toList ++ ".extent".toList := by
  rw [String.append_assoc]; rfl

theorem ending_iff : ByteFields.isExtent text ↔ Ending text := by
  simp only [ByteFields.isExtent,Bool.and_eq_true,decide_eq_true_eq,Text.endsWith_iff]
  constructor
  · rintro ⟨bytes,cs,eq⟩
    have filled : cs ≠ [] := by
      intro e
      have w := size eq
      simp [e] at w; omega
    refine ⟨String.mk cs,filled,String.ext ?_⟩
    change text.toList = (String.mk cs ++ "." ++ "extent").toList
    rw [suffix]
    exact eq
  · rintro ⟨n,filled,rfl⟩
    have tail := suffix n
    have w := size tail
    have pos := Text.width_pos filled
    exact ⟨by omega,_,tail⟩

theorem Pair.last_field (p : Pair s '.' n k) (e : Ending s) : k = "extent" := by
  obtain ⟨owner,_,rfl⟩ := e
  have one := pair_iff.mpr p
  have term := Text.split_last owner '.' (field := "extent") (by decide)
  have same := one.symm.trans term
  simpa using congrArg List.getLast? same

theorem Owner.unique (a : Owner s n) (b : Owner s m) : n = m := by
  have eq := (pair_iff.mpr a.2).symm.trans (pair_iff.mpr b.2)
  simpa using eq

theorem owner_iff : ByteFields.isExtent text ∧ text.splitOn "." = [n,"extent"] ↔ Owner text n := by
  change _ ∧ text.splitOn (String.singleton '.') = _ ↔ _
  rw [ending_iff,pair_iff]; rfl

end ViveProofs.CoreSyntax.Physical.Bytes
