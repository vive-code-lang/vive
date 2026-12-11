-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Lexical.Collect
import ViveProofs.Inference.Bodies.Output.Requests

/-! A monomorphic unit set has an empty numeric
    template catalog. Its template usage, purity and
    export checks then accept the emitted functions. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Templates (Input Table Visible candidate schemes)
open Elaboration.Templates (checkPure checkPublicPure exported)

def Monomorphic (units : Array Input) := ∀ u ∈ units, ∀ d ∈ u.2.declarations, candidate d = none

private theorem fold_fixed {f : α → β → α} {xs : Array β} {a : α} (fixed : ∀ b ∈ xs, f a b = a) : xs.foldl f a = a := by
  have step (ys : List β) (h : ∀ b ∈ ys, f a b = a) : ys.foldl f a = a := by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.foldl_cons,h y (.head _)]; exact ih (fun _ k => h _ (.tail _ k))
  simpa using step xs.toList (by simpa)

theorem Monomorphic.empty (h : Monomorphic units) : schemes env units = {} := by
  unfold schemes
  apply fold_fixed
  intro u hit
  unfold Inference.Templates.group
  apply fold_fixed
  exact fun d m => by simp [Inference.Templates.add,Inference.Templates.described,h u hit d m]

theorem Monomorphic.goal (h : Monomorphic units) : Inference.Templates.Lexical.WellFormed units env pub :=
  ⟨fun u hit d m _ _ exists_ => by simp [h u hit d m] at exists_,by simp [Inference.Templates.Lexical.Verified,h.empty]⟩

theorem Monomorphic.collected (h : Monomorphic units) : Elaboration.Templates.collect units env pub = .ok {} :=
  (Inference.Templates.Lexical.collect_iff ..).mpr ⟨h.goal,h.empty.symm⟩

theorem demanded : Inference.Templates.Demanded {} pub [] := by simp [Inference.Templates.Demanded]

theorem local_pure {ids : Visible} (empty_ : ids.toList = []) (env : TypeEnv) (fs) : checkPure env fs ids = .ok () := by
  unfold checkPure
  dsimp only
  rw [empty_,CallClosure.walk.eq_def]
  rfl

theorem public_pure (env : TypeEnv) (fs pub) : checkPublicPure env fs {} pub = .ok () := by
  have roots : Elaboration.Templates.publicRoots {} pub = [] := by simp [Elaboration.Templates.publicRoots]
  unfold checkPublicPure
  rw [roots,CallClosure.walk.eq_def]
  have nil_ : ({} : Visible).toList = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp
  exact local_pure nil_ env fs

theorem exported_empty (env : TypeEnv) (pub) : exported env {} pub = .ok #[] := by
  have empty_ : ({} : Table).toList = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨k,v⟩ hit
    have x := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit
    simp at x
  unfold exported
  rw [Std.HashMap.foldM_eq_foldlM_toList,empty_]
  rfl

theorem no_instances : Output.noInstances.toList = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k
  simp [Output.noInstances,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

end ViveProofs.Inference.Bodies.Finalization
