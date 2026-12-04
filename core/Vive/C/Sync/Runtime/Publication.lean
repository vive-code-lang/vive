-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Oracle

/-! A finite check of the selected declaration profiles suffices to derive ABI publication for every completed raw synchronization request. The host’s private allocation state and the pending worker are independent of the caller’s Reference memory. -/
namespace Vive.C.Sync.Runtime

open Core.Reference (Slots Memory Effect)
open Core.Reference.Provider (Oracle Supplies)
open Core.Reference.Library
open Dialogue (Published Matches)
open TaskGroup (Store)
variable {s : Installed text} {oracle : Oracle σ} {map : σ → Store}

def profile (sym : String) := (Shared.named sym).map Shared.Op.profile <|> (Atomic.named sym).map Atomic.Op.profile

@[simp] theorem shared_profile (op : Shared.Op) : profile op.symbol = some op.profile := by simp [profile]
@[simp] theorem atomic_profile (op : Atomic.Op) : profile op.symbol = some op.profile := by simp [profile,unique]

def Agrees (d : Core.Proc) : Prop :=
  match d.nativeLeaf with
  | some (.external sym) => ∀ layout ∈ profile sym, Dialogue.abi d = layout
  | _ => True

instance : Decidable (Agrees d) := by unfold Agrees; split <;> infer_instance

def Profiles (p : Core.Checked) := ∀ q ∈ p.procs, Agrees q.decl
instance : Decidable (Profiles p) := by unfold Profiles; infer_instance

theorem publishes {q : Core.Proc} (checked : Agrees q) (external_ : q.nativeLeaf = some (.external sym))
    (sent : perform s e sym args m a = .ok (some out,b)) :
    Published q args out.ok out.slots := by
  apply Matches.published
  simp only [Agrees,external_] at checked
  rcases recognized sent with ⟨op,rfl⟩|⟨op,rfl⟩
  · rw [checked _ (shared_profile op)]
    obtain ⟨q',t,_,sup,step,see,rfl⟩ := issued sent
    obtain ⟨rfl,rfl⟩ := Shared.decoded sup
    exact (step.matched see).1
  · rw [checked _ (atomic_profile op)]
    obtain ⟨q',t,_,sup,_,run_,see,rfl⟩ := invoked sent
    obtain ⟨rfl,rfl⟩ := Atomic.decoded sup
    cases Option.some.inj see
    exact Atomic.matched s.atom run_

theorem Implements.published (sup : Implements s ty oracle map) (shape : Profiles p) : Supplies p oracle Published := by
  intro name q leaf found hit args m host out next r
  obtain ⟨sym,e,a,b,rfl,_,_,sent⟩ := sup r
  have checked := shape q (List.mem_of_find?_eq_some (Core.Reference.Provider.resolved found))
  exact publishes checked hit sent

end Vive.C.Sync.Runtime
