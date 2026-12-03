-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Nominal
import ViveProofs.CoreSyntax.Header.Clauses

/-! Derivation names are distinct and their order is part of
    the issued record. The marker introduces at least one name. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (ValueUse)
open Vive.Frontend.RecordSource (derivedUse readDerives)
open Header (bind_iff)

def operation : ValueUse → String
  | .duplicate => "copy"
  | .forget => "forget"
  | .share => "share"

theorem derived_iff : derivedUse token = .ok use ↔ token = operation use := by
  constructor
  · intro h
    unfold derivedUse at h
    split at h <;> cases h <;> rfl
  · rintro rfl; cases use <;> rfl

private theorem names (words : List String) :
    words.mapM derivedUse = .ok ops ↔ words = ops.map operation := by
  induction words generalizing ops with
  | nil => cases ops <;> simp [pure,Except.pure]
  | cons w ws ih =>
    simp only [List.mapM_cons,bind_iff,derived_iff,ih,pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro ⟨u,rfl,us,rfl,rfl⟩; rfl
    · cases ops with
      | nil => simp
      | cons u us =>
        rintro same
        exact ⟨u,(List.cons.inj same).1,us,(List.cons.inj same).2,rfl⟩

def Derivations (suffix : List String) (ops : List ValueUse) :=
  (suffix = [] ∧ ops = []) ∨ (suffix = "derive" :: ops.map operation ∧ ops ≠ [] ∧ ops.Nodup)

theorem derives_iff (canonical : suffix = [] ∨ ∃ words, suffix = "derive" :: words) :
    readDerives suffix = .ok ops ↔ Derivations suffix ops := by
  rcases canonical with rfl | ⟨ws,rfl⟩
  · simp [readDerives,Derivations,bind,Except.bind,pure,Except.pure,eq_comm]
  simp only [Derivations,List.cons.injEq,true_and,List.cons_ne_nil,false_and,false_or]
  unfold readDerives
  rw [bind_iff]
  constructor
  · rintro ⟨us,map,done⟩
    split at done
    · contradiction
    · rename_i valid
      cases done
      simp at valid
      exact ⟨(names ws).mp map,valid⟩
  · rintro ⟨same,nonempty,unique⟩
    exact ⟨ops,(names ws).mpr same,by simp [nonempty,unique]; rfl⟩

end ViveProofs.CoreSyntax.Physical.Nominal
