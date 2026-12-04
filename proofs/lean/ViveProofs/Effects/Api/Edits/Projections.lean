-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Plain
import ViveProofs.Parser.Capture.Admission

/-! Projection groups require a provider. The parser admits
    a nonempty list of names; expansion of even its first
    member needs a supplied catalogue. Consequently every
    provider-free graph retains its original declarations. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open Vive.Core.Result (bind_ok)
open Parser.Declarations (Item completeBodies)

private theorem full (h : Item completeBodies path role start decl stop) (out : decl.value = .projection #[] ty) : False := by
  cases h with
  | defined vis body =>
    cases body with
    | callable _ _ _ => cases out
    | projection _ read =>
      cases read with
      | group _ _ names _ _ _ _ =>
        cases out
        cases names
    | implementation _ impl => cases impl; cases out
    | frame _ frame => cases frame; cases out
    | nominal _ _ read => cases read <;> rename_i h <;> cases h <;> cases out

private theorem every {f : α → σ → Except String (ForInStep σ)} {xs : Array α}
    (P : α → Prop) (run : forIn xs init f = .ok out)
    (next : ∀ x s t, f x s = .ok t → ∃ s', t = .yield s' ∧ P x) : ∀ x ∈ xs, P x := by
  rw [←Array.forIn_toList] at run
  simp only [←Array.mem_toList]
  generalize xs.toList = ys at run ⊢
  induction ys generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,step,rest⟩ := bind_ok run
    obtain ⟨_,rfl,ok⟩ := next _ _ _ step
    exact List.forall_mem_cons.mpr ⟨ok,ih rest⟩

private def Inert (d : Decl) := ∀ names ty, d.value = .projection names ty → names = #[]

private theorem external (run : Operations.expandProjections path m none options = .ok out) : ∀ d ∈ m.declarations, Inert d := by
  unfold Operations.expandProjections at run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,loop,_⟩ := bind_ok run
    apply every Inert loop
    intro d s p ok
    split at ok
    · rename_i names ty eq
      obtain ⟨v,steps,ret⟩ := bind_ok ok
      cases Except.ok.inj ret
      refine ⟨v,rfl,?_⟩
      have reject : ∀ x ∈ names, False := by
        apply every (fun _ => False) steps
        intro k prev new_ read
        split at read <;> contradiction
      intro _ _ use_
      cases eq.symm.trans use_
      cases names with
      | mk ns =>
        cases ns with
        | nil => rfl
        | cons x xs => exact (reject x (by simp)).elim
    · rename_i no
      cases Except.ok.inj ok
      exact ⟨_,rfl,fun _ _ val => (no _ _ val).elim⟩
  · rename_i plain
    intro d mem names ty slot
    exact (plain (Array.any_eq_true'.mpr ⟨d,mem,by simp [slot]⟩)).elim

theorem unprojected (load : ModuleGraph.restore c docs = .ok g) (ok : Frontend.admit g none opts = .ok front)
    (ordinary : front.operations = none) : Unprojected g := by
  obtain ⟨_,_,expand,_⟩ := prepared_units ok ordinary
  have every_ := (ViveProofs.Surface.Rewrite.mapM_ok ..).mp expand
  intro u mem
  obtain ⟨_,_,step⟩ := every_.mem_left mem
  obtain ⟨_,read,_⟩ := bind_ok step
  have outside := external read
  have doc := (Parser.Capture.restore_provenance load).document mem
  apply Bool.eq_false_iff.mpr
  intro active
  obtain ⟨d,row,has⟩ := Array.any_eq_true'.mp active
  obtain ⟨_,_,_,_,_,decl⟩ := doc.member row
  cases val : d.value <;> simp [val] at has
  rw [outside d row _ _ val] at val
  exact full decl val

end ViveProofs.Effects.Api.Edits
