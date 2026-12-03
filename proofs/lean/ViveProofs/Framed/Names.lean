-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs
import ViveProofs.Packages.Naming

/-! A private lexical place has an identifier-shaped name so that it
    can be a receiver in a qualified field path. Its stem rules out
    the formal names and all spellings in the enclosing token stream. -/
namespace ViveProofs.Framed
open Vive.Compiler.Correspondence.Framed
open Packages.Naming
open Vive.Core.KeyLower (freshPrefix)

private def Shaped (s : String) := ∃ n, s = extension n
private def Extends (short long : String) := ∃ suffix, long = short ++ suffix

private theorem Extends.trans (a : Extends s t) (b : Extends t u) : Extends s u := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact ⟨x ++ y, String.append_assoc ..⟩

private theorem Shaped.extends (a : Shaped s) (b : Shaped t) (le : s.length ≤ t.length) :
    Extends s t := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  have h : i ≤ j := by simpa [extension] using le
  refine ⟨String.mk (List.replicate (j-i) '_'),?_⟩
  apply String.ext
  change "__vive_".data ++ List.replicate j '_' =
    ("__vive_".data ++ List.replicate i '_') ++ List.replicate (j-i) '_'
  rw [List.append_assoc,List.replicate_append_replicate, Nat.add_sub_of_le h]

private theorem shaped (key : String) : Shaped (freshPrefix key) := by
  obtain ⟨i,h,_⟩ := shortest key
  exact ⟨i,h⟩

private theorem selected (key : String) (h : Shaped s) :
    Shaped (reserve s key) ∧ Extends s (reserve s key) ∧ Extends (freshPrefix key) (reserve s key) := by
  unfold reserve
  dsimp only
  have k := shaped key
  split
  · exact ⟨k,h.extends k (by omega),k.extends k (by omega)⟩
  · exact ⟨h,h.extends h (by omega),k.extends h (by omega)⟩

private theorem longest (names : List String) (h : Shaped s) :
    Extends s (names.foldl reserve s) ∧ ∀ n ∈ names, Extends (freshPrefix n) (names.foldl reserve s) := by
  induction names generalizing s with
  | nil => exact ⟨h.extends h (Nat.le_refl _),by simp⟩
  | cons n ns ih =>
    obtain ⟨fits,left,right⟩ := selected n h
    obtain ⟨more,rest⟩ := ih fits
    exact ⟨left.trans more,List.forall_mem_cons.mpr ⟨right.trans more,rest⟩⟩

theorem private_apart {names : List String} (h : n ∈ names) (suffix : String) :
    privatePrefix names ++ suffix ≠ n := by
  obtain ⟨t,eq⟩ := (longest names (shaped "")).2 n h
  rw [privatePrefix,eq,String.append_assoc]
  exact apart _ _

theorem private_distinct {names : List String} {i j : Nat}
    (h : privatePrefix names ++ toString i = privatePrefix names ++ toString j) : i = j := by
  have eq := congrArg String.toList h
  apply decimal
  apply String.ext
  exact List.append_cancel_left eq

/-- In every lexical context the generated key is disjoint from the
    enclosing spellings. Its suffix is the local declaration ordinal. -/
theorem temporary_apart {t : Environment} {ctx : Context}
    (made : ((temporary ty).run ctx).run t = .ok (n,next))
    (original : key ∈ spellings ctx.source) : n ≠ key := by
  cases made
  rw [ctx.privateStem.property]
  exact private_apart original _

end ViveProofs.Framed
