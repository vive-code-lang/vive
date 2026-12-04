-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Homes
import ViveProofs.Diagnostics.KeySources.Library

/-! Generated keys have fresh, monomorphic declarations. The captured
    lexical recipes supply that header by construction. The independent
    reader also proves that capture preserves the entire parsed library. -/
namespace ViveProofs.Typing.Producer.Templates

open Vive.Core Check.Homes
open ViveProofs.Diagnostics.KeySources

def Header (d : Proc) := d.params = [] ∧ d.floatFamily = false ∧ Clean d

instance (d : Proc) : Decidable (Header d) := by unfold Header Clean Free; infer_instance

/-- The captured declarations supplied to key generation. -/
def Library := ∀ parsed, Vive.Frontend.fromFiles files = .ok parsed → ∀ d ∈ (Keys.recipes parsed.program).procs, Header d

theorem supplied : Library := by
  intro parsed _ d member
  obtain ⟨src,_,rfl⟩ := List.mem_map.mp member
  refine ⟨rfl,rfl,?_,?_⟩ <;> simp [Keys.recipe,Free]

private theorem fresh (slots : List Slot) (h : Free slots) :
    (slots.map fun s => {s with placeHome := none}) = slots := by
  apply Eq.trans _ (List.map_id _)
  apply List.map_congr_left
  intro s m
  rw [←h s m]
  rfl

theorem recipe_eq (h : Header d) : Keys.recipe d = d := by
  unfold Keys.recipe
  dsimp only
  rw [fresh _ h.2.2.1,fresh _ h.2.2.2,←h.1,←h.2.1]

theorem recipes_eq (h : ∀ d ∈ p.procs, Header d) : Keys.recipes p = p := by
  have stages : p.procs.map Keys.recipe = p.procs :=
    (List.map_congr_left fun d m => recipe_eq (h d m)).trans (List.map_id _)
  simp [Keys.recipes,stages]

/-- Checking the authored headers independently establishes that the
    captured library equals the entire parsed input. -/
def Unmodified := ∀ parsed, Vive.Frontend.fromFiles files = .ok parsed → Keys.recipes parsed.program = parsed.program

theorem Unmodified.generate (same : Unmodified) :
    Keys.generate rs req name helpers =
      Keys.generateFrom (Thunk.mk fun _ => (Vive.Frontend.fromFiles files).map (·.program)) rs req name helpers := by
  let captured := Thunk.mk fun _ => (Vive.Frontend.fromFiles files).map (fun d => Keys.recipes d.program)
  let parsed := Thunk.mk fun _ => (Vive.Frontend.fromFiles files).map (·.program)
  have eq : captured = parsed := by
    apply Thunk.ext
    change (Vive.Frontend.fromFiles files).map _ = (Vive.Frontend.fromFiles files).map _
    cases h : Vive.Frontend.fromFiles files with
    | error _ => rfl
    | ok d => exact congrArg Except.ok (same d h)
  change Keys.generateFrom captured _ _ _ _ = Keys.generateFrom parsed _ _ _ _
  rw [eq]

def original : Result (PLift Unmodified) :=
  match h : Vive.Frontend.fromFiles files with
  | .error e => .error e
  | .ok p =>
    if clear : ∀ d ∈ p.program.procs, Header d then
      .ok ⟨fun _ eq => Except.ok.inj (h.symm.trans eq) ▸ recipes_eq clear⟩
    else .error "structural key library requires ordinary concrete headers"

def read : Result (PLift Library) := original.map (fun _ => ⟨supplied⟩)

private theorem blocks (args : Free xs) (locals : Free ys) :
    Header (Keys.fromBlocks name src xs ys outs parts_) := ⟨rfl,rfl,args,locals⟩

private theorem updated (ok : Header d) : Header (worker name helpers kind t d) := by
  refine ⟨ok.1,ok.2.1,?_,ok.2.2.2⟩
  simp only [worker]
  split <;> try exact ok.2.2.1
  have args := ok.2.2.1
  cases h : d.args with
  | nil => exact free_nil
  | cons x rest =>
    simp only [h,free_cons] at args
    exact (free_cons _).mpr args

private theorem every {xs : List Slot} (ok : xs.all (·.placeHome.isNone)) : Free xs := by
  simpa only [Free,List.all_eq_true,Option.isNone_iff_eq_none] using ok

private theorem derived (lib : ∀ d ∈ source.procs, Header d)
    (made : Derived source rs name rename req q) : Header q := by
  cases made with
  | owned kind part t _ =>
    unfold Keys.owned
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | apply blocks | exact every rfl | split
  | integer kind domain =>
    unfold Keys.integerTraversal
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | apply blocks | exact every rfl | split
  | record kind sym ts found =>
    unfold Keys.recordTraversal
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | apply blocks | exact every rfl | split
  | template _ _ h => exact updated (lib _ (List.mem_of_find?_eq_some h))

theorem headers (h : Keys.generate rs requests name helpers = .ok out)
    (cert : requests = [] ∨ Library) : ∀ d ∈ out, Header d := by
  rcases cert with rfl|cert
  · change Except.ok [] = .ok out at h
    cases h; simp
  rcases generated h with ⟨_,rfl⟩|⟨lib,parsed,run⟩
  · simp
  intro d mem
  rcases run.member mem with ⟨_,_,item⟩|⟨d,src,rfl⟩
  · exact derived (cert lib parsed) item
  · exact cert lib parsed d src

end ViveProofs.Typing.Producer.Templates
