-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Bytes.Field
import ViveProofs.Text.Suffix
import ViveProofs.Text.Join
import ViveProofs.Text.Qualified

/-! An extent candidate has a nonempty receiver followed by .extent. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteFields)
open Text (width)

def Ending (s : String) := ∃ n : String, n.toList ≠ [] ∧ s = n ++ "." ++ "extent"
def Owner (s name : String) := Ending s ∧ s = name ++ "." ++ "extent"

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
  have eq := (Text.qualified_iff.mpr ⟨a.2,by decide⟩).symm.trans (Text.qualified_iff.mpr ⟨b.2,by decide⟩)
  exact congrArg Prod.fst (Option.some.inj eq)

theorem owner_iff : ByteFields.isExtent text ∧ Vive.Identifier.qualified text = some (n,"extent") ↔ Owner text n := by
  rw [ending_iff,Text.qualified_iff]
  simp [Owner]

end ViveProofs.CoreSyntax.Physical.Bytes
