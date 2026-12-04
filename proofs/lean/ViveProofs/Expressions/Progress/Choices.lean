-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Supplier

/-! Resolve nondeterministic provider replies with a choice for each
    invocation. An applicable recorded reply takes priority. Any
    other supported request receives one of its permitted replies. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
abbrev Tape (α : Type) := Nat → Option α
abbrev Responses (σ : Type) := Tape (Effect × σ)

private noncomputable def pick (valid : α → Prop) (wanted : Option α) : Option α := by
  classical
  exact if ∃ x, wanted = some x ∧ valid x then wanted else if h : ∃ x, valid x then some h.choose else none

private theorem pick_sound (h : pick valid wanted = some x) : valid x := by
  unfold pick at h
  split at h
  · rename_i found
    obtain ⟨y,e,v⟩ := found
    rwa [Option.some.inj (e.symm.trans h)] at v
  · split at h
    · rename_i found
      rw [←Option.some.inj h]
      exact found.choose_spec
    · contradiction

private theorem pick_wanted (v : valid x) : pick valid (some x) = some x := by simp [pick,v]

private theorem pick_possible (v : ∃ x, valid x) : ∃ x, pick valid wanted = some x := by
  unfold pick
  split
  · rename_i found
    obtain ⟨x,eq,_⟩ := found
    exact ⟨x,eq⟩
  · exact ⟨_,rfl⟩

def resolve (oracle : Provider.Oracle σ) (choices : Responses σ) : Provider.Oracle (σ × Nat) :=
  fun leaf slots mem before ret after_ =>
    pick (fun x => oracle leaf slots mem before.1 x.1 x.2) (choices before.2) = some (ret,after_.1) ∧ after_.2 = before.2+1

namespace resolve
variable {oracle : Provider.Oracle σ} {choices : Responses σ}

theorem forget (h : resolve oracle choices key args mem before val after_) : oracle key args mem before.1 val after_.1 :=
  pick_sound (valid := fun x : Effect × σ => oracle key args mem before.1 x.1 x.2) h.1

theorem recorded (h : oracle key args mem st val next) (choice : choices i = some (val,next)) :
    resolve oracle choices key args mem (st,i) val (next,i+1) := by
  unfold resolve
  rw [choice]
  exact ⟨pick_wanted h,rfl⟩

theorem functional : Provider.Functional (resolve oracle choices) := by
  intro _ _ _ _ left right a b x y
  obtain ⟨rfl,h⟩ := Prod.mk.inj (Option.some.inj (x.1.symm.trans y.1))
  exact ⟨rfl,Prod.ext h (x.2.trans y.2.symm)⟩

theorem supplier (ok : Supplier g enabled oracle) : Supplier g enabled (resolve oracle choices) where
  supplied := by
    intro name q leaf hit native args mem st out z h
    exact ok.supplied name q leaf hit native args mem st.1 out z.1 (forget h)
  ready := by
    rintro en mem ⟨st,i⟩ name q leaf args hit native actual
    obtain ⟨val,z,h⟩ := ok.ready en mem st name q leaf args hit native actual
    have possible : ∃ pair : Effect × σ, oracle leaf args mem st pair.1 pair.2 := ⟨(val,z),h⟩
    obtain ⟨⟨reply,last⟩,e⟩ := pick_possible (wanted := choices i) possible
    exact ⟨reply,(last,i+1),e,rfl⟩

end resolve

end ViveProofs.Expressions.Progress
