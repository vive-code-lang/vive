-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Packing
import Vive.Core.Reference.Typing.Loans.Stored.Opening

/-! The auxiliary nominal family identifies the payloads for which
    a program uses stored ancestry. The empty family recovers the
    direct-projection rule. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
variable {g : Env} {op : Op} {i : Nat}

def Anchored (names : List String) (g : Env) (i : Nat) :=
  tracks names (g.ty i) && match g.roots i with
    | some (.exact j none) => readType (g.ty j)
    | _ => false

theorem anchored (h : Anchored names g i) :
    tracks names (g.ty i) ∧ ∃ j, g.roots i = some (.exact j none) ∧ readType (g.ty j) := by
  obtain ⟨marked,ok⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨marked,?_⟩
  split at ok <;> try contradiction
  exact ⟨_,by assumption,ok⟩

def reads (names : List String) (g : Env) : Op → Bool
  | .unpack a fields => !partitioned g (.unpack a fields) && Anchored names g a
  | .caseOf a _ _ false => Anchored names g a
  | _ => false

theorem opened (h : reads names g op) :
    ∃ a ids, Opens op a ids ∧ partitioned g op = false ∧ Anchored names g a := by
  unfold reads at h
  split at h
  · obtain ⟨ordinary,at_⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_,_,.record,by simpa using ordinary,at_⟩
  · exact ⟨_,_,.variant,rfl,h⟩
  contradiction

def Extractable (names : List String) (g : Env) (op : Op) (src dst : Nat) :=
  tracks names (g.ty src) ∧ g.roots src = g.roots dst ∧ partitioned g op = false ∧ forgettable (g.slot dst) = false

instance : Decidable (Extractable names g op src dst) := by unfold Extractable; infer_instance

def Edit (names : List String) (g : Env) (op : Op) (i : Nat) : Prop := match op with
  | .pack dst ids | .inject dst _ ids => i ∈ ids ∨ (i = dst ∧ Packable names g dst ids)
  | .unpack src ids | .caseOf src _ ids false => i = src ∨ (i ∈ ids ∧ Extractable names g op src i)
  | .move src dst => i = src ∨ (i = dst ∧ g.roots src = g.roots dst)
  | .drop src => i = src
  | _ => False

instance : Decidable (Edit names g op i) := by unfold Edit; split <;> infer_instance

def Edits (names : List String) (g : Env) (op : Op) :=
  ∀ x ∈ (operands op).1, mutates op x.1 → tracks names (g.ty x.2) → Edit names g op x.2

instance : Decidable (Edits names g op) := by unfold Edits; infer_instance

def Step (names : List String) (g : Env) (op : Op) := (Direct g op ∨ reads names g op) ∧ Edits names g op

instance : Decidable (Step names g op) := by unfold Step; infer_instance

theorem Step.empty (h : Direct g op) : Step [] g op := by
  refine ⟨.inl h,?_⟩
  intro x _ _ bad
  rw [tracks_empty] at bad
  contradiction

theorem Step.independent (h : Step names g op) : Independent g op := by
  obtain direct | payload := h.1
  · exact direct.independent
  obtain ⟨_,_,_,ok,_⟩ := opened payload
  exact fun _ _ => ok

theorem Edits.changed (all : Edits names g op) (marked : tracks names (g.ty i)) : Edit names g op i ∨ Avoids i op := by
  by_cases ok : Edit names g op i
  · exact .inl ok
  right
  intro x mem mutate same
  subst i
  exact ok (all x mem mutate marked)

end Vive.Core.Reference.Typed.Loans.Stored
