-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Provider.Label
import ViveProofs.CoreSyntax.Physical.Provider.Guards

/-! The effect reader resolves a named protocol transition to
    physical argument indices with its wait and occupancy constraints. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Core (Proc Slot)
open Vive.Core.Effects (Wait)
open Header (bind_iff)

inductive Contract (p : Proc) (nowait : Bool) : String → Vive.Core.Effects.Provider → Prop
  | pure : Contract p nowait "pure" ⟨"pure",none,.immediate,none⟩
  | effect (text : Subject spec label body) (role : Role label k)
      (sched : nowait → k = .unknown) (args : Selection p.args body (i,s) flag)
      (identity : Identity p k s) (mode : Flag k flag) :
      Contract p nowait spec ⟨label,some i,if nowait then .immediate else k,flag.map Prod.fst⟩

theorem effect_iff : Vive.Frontend.Provider.read p nowait text = .ok result ↔ Contract p nowait text result := by
  constructor
  · intro h
    unfold Vive.Frontend.Provider.read at h
    by_cases pure_ : text = "pure"
    · subst text
      cases h
      exact .pure
    simp only [beq_iff_eq,pure_,if_false,pure_bind] at h
    obtain ⟨⟨label,body⟩,spec,h⟩ := bind_iff.mp h
    dsimp only at h
    by_cases blocked : nowait && Wait.parse label != .unknown
    · rw [if_pos blocked] at h
      contradiction
    rw [if_neg blocked] at h
    have sched : nowait → Wait.parse label = .unknown := by simpa using blocked
    obtain ⟨⟨⟨i,s⟩,flag⟩,inputs,h⟩ := bind_iff.mp h
    obtain ⟨_,valid,h⟩ := bind_iff.mp h
    obtain ⟨_,ok,h⟩ := bind_iff.mp h
    cases h
    exact .effect (subject_iff.mp spec) (role_iff.mp rfl) sched (inputs_iff.mp inputs)
      (identity_iff.mp valid) (flag_iff.mp ok)
  · intro h
    cases h with
    | pure => rfl
    | effect text role sched args valid flag =>
      have same := role_iff.mpr role
      cases same
      simp only [Vive.Frontend.Provider.read,beq_iff_eq,text.named,if_false,pure_bind,subject_iff.mpr text,bind,Except.bind,
        inputs_iff.mpr args,identity_iff.mpr valid,flag_iff.mpr flag,pure,Except.pure]
      cases nowait <;> simp_all

theorem Contract.operand (h : Contract p nowait spec result) (at_ : result.slot = some i) :
    ∃ s, p.args[i]? = some s ∧ Identity p (Wait.parse result.effect) s := by
  cases h with
  | pure => cases at_
  | effect _ role _ args valid _ =>
    cases Option.some.inj at_
    exact ⟨_,args.target,(role_iff.mpr role).symm ▸ valid⟩

theorem Contract.flag (h : Contract p nowait spec result) (at_ : result.mode = some j) :
    ∃ s, p.args[j]? = some s ∧ UsesFlag (Wait.parse result.effect) ∧ LiveWord s := by
  cases h with
  | pure => cases at_
  | effect _ role _ args _ ok =>
    obtain ⟨⟨i,s⟩,e,rfl⟩ := Option.map_eq_some'.mp at_
    have mode := ok _ e
    rw [←role_iff.mpr role] at mode
    exact ⟨s,(e ▸ args).mode,mode⟩

theorem Contract.creation (h : Contract p nowait spec result) (creates : Creates (Wait.parse result.effect)) :
    ∃ i s, result.slot = some i ∧ p.args[i]? = some s ∧ Fresh p s := by
  cases h with
  | pure => simp [Creates,Wait.parse] at creates
  | effect _ role _ args valid _ =>
    rw [role_iff.mpr role] at creates
    exact ⟨_,_,rfl,args.target,valid.1 creates⟩

end ViveProofs.CoreSyntax.Physical.Provider
