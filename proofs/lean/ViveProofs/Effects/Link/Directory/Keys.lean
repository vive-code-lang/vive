-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Directory.Owner

/-! A successful reference has a canonical spelling derived
    from its lexical qualifier and member. Predefined type
    names are local when the source has declared that name. -/
namespace ViveProofs.Effects.Link.Directory
open Vive.Surface
open Vive.Surface.Resolve

open Vive.Core.Result (bind_ok)

def nominal (g : ModuleGraph) (u : UnitSource) (name : String) :=
  if (Intrinsic.lookup? name (declaresType u)).isSome then name else address g u true name

def localType (g : ModuleGraph) (u : UnitSource) (ps : List String) (name : String) :=
  if ps.contains name then name else nominal g u name

theorem type_name (binders : Matches s u) (ok : typeName (Names.collect g) s t = .ok name) :
    name.text = nominal g u t.text := by
  unfold typeName at ok
  dsimp only at ok
  unfold nominal
  rw [←binders.types]
  split at ok <;> rename_i branch
  · rw [if_pos branch]
    cases ok; rfl
  rw [if_neg branch]
  simp only [pure_bind] at ok
  obtain ⟨⟨owner,n,d⟩,member_,ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases Except.ok.inj ok
  unfold address
  rw [location binders member_]
  exact key ..

theorem callable (binders : Matches s u) (ok : functionName (Names.collect g) s t = .ok name) :
    name.text = address g u false t.text := by
  unfold functionName at ok
  obtain ⟨⟨owner,n,d⟩,member_,ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases Except.ok.inj ok
  unfold address
  rw [location binders member_]
  exact key ..

theorem binder (headers : Matches s u) (ok : scopedTypeName (Names.collect g) s ps t = .ok name) :
    name.text = localType g u (ps.toList.map Token.text) t.text := by
  have flag : ps.any (·.text == t.text) = (ps.toList.map Token.text).contains t.text := by
    rw [Bool.eq_iff_iff]
    rw [Array.any_eq_true']
    simp
  unfold localType
  rw [←flag]
  unfold scopedTypeName at ok
  split at ok
  · rw [if_pos (by assumption)]
    cases ok; rfl
  rw [if_neg (by assumption)]
  exact type_name headers ok

end ViveProofs.Effects.Link.Directory
