-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Homes
import ViveProofs.Diagnostics.KeySources.Library

/-! Concrete synthesized keys have fresh slots. A single proof about the
    embedded lexical library supplies the header premise for every
    specialization that uses its parsed templates. -/
namespace ViveProofs.Typing.Producer.Templates

open Vive.Core Check.Homes
open ViveProofs.Diagnostics.KeySources

def Header (d : Proc) := d.params = [] ∧ d.floatFamily = false ∧ Clean d

instance (d : Proc) : Decidable (Header d) := by unfold Header Clean Free; infer_instance

def Library := ∀ parsed, Vive.Frontend.fromFiles files = .ok parsed → ∀ d ∈ parsed.program.procs, Header d

def read : Result (PLift Library) :=
  match h : Vive.Frontend.fromFiles files with
  | .error e => .error e
  | .ok p =>
    if clear : ∀ d ∈ p.program.procs, Header d then
      .ok ⟨fun _ eq => Except.ok.inj (h.symm.trans eq) ▸ clear⟩
    else .error "structural key library requires ordinary concrete headers"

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
