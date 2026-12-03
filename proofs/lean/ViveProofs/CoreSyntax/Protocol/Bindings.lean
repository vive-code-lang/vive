-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Authority
import ViveProofs.CoreSyntax.Frame.Groups.Policy

/-! Member substitution in a grouped signature acts on identifier
    tokens. A hidden member gets a name beginning with a parenthesis,
    and a visible member keeps its own name. -/
namespace ViveProofs.CoreSyntax.Protocol.Groups
open Vive.Source (Field Formal Signature)
open Vive.Frontend.Layouts (hiddenName MemberNames)
open Schemas Schemas.Groups
open Layouts (Matches)

private theorem name (h : Header.Name n) : n.startsWith "@" = false := by
  exact (h.unmarked (after := []) (by simp)).1

private theorem hidden (n : String) (rest : List Char) :
    (String.mk ((hiddenName n).toList ++ rest)).startsWith "@" = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have := marker.mp hit
  simp [hiddenName,String.toList] at this
  cases this

def Substitution (ns : MemberNames) := ∀ n, binding ns n = n ∨
  (Header.Name n ∧ binding ns n = hiddenName n)

theorem substitution (schemas : Collection ms fs) (pairs : Matches (Trace fs ns) who.slots formals_)
    (table_ : ns = bindings fs who) : Substitution ns := by
  intro n
  unfold binding
  cases eq : ns.lookup n
  · exact .inl rfl
  rename_i target
  have m : (n,target) ∈ ns := by
    obtain ⟨_,_,shape,_⟩ := List.lookup_eq_some_iff.mp eq
    rw [shape]; simp
  rw [table_] at m
  obtain ⟨s,hit,same⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  obtain ⟨f,_,t⟩ := pairs.target hit
  unfold internal
  split
  · exact .inr ⟨Trace.key schemas t,rfl⟩
  · exact .inl rfl

theorem Substitution.plain (keys : Substitution ns) (valid : Header.Name n) :
    (binding ns n).startsWith "@" = false := by
  rcases keys n with eq | ⟨_,eq⟩ <;> rw [eq]
  · exact name valid
  · simpa using hidden n []

private theorem prefix_ (w : String) (tag : w.startsWith "@") : (fieldName w).startsWith "@" := by
  obtain ⟨xs,eq⟩ := List.head?_eq_some_iff.mp (marker.mp tag)
  rw [marker]
  change w.data = _ at eq
  simp [fieldName,eq]

theorem Substitution.stable (keys : Substitution ns) : Stable (Schemas.Groups.renamed ns) := by
  intro w
  rcases keys (fieldName w) with same | ⟨well,hide⟩
  · rw [retains_word same]
    exact ⟨rfl,fun _ => rfl⟩
  · have no : ¬w.startsWith "@" := fun h => Bool.eq_false_iff.mp (name well) (prefix_ w h)
    unfold Schemas.Groups.renamed
    dsimp only
    rw [hide,hidden]
    exact ⟨(Bool.eq_false_iff.mpr no).symm,fun h => False.elim (no h)⟩

end ViveProofs.CoreSyntax.Protocol.Groups
