-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Dispatch
import ViveProofs.CoreSyntax.Header.Clauses

/-! Physical indexed calls. Each delimiter closes a clause at its
    first standalone token. The first target is required, and
    targets retain their declaration order. -/
namespace ViveProofs.CoreSyntax.Dispatch
open Vive.Source (Dispatch)
open Header (Split splitClause_iff bind_iff)

def Indexed (ws : List String) :=
  ∃ op tag rest, ws = op :: tag :: "in" :: rest ∧ (op = "dispatch" ∨ op = "taildispatch")

inductive Reads : List String → Dispatch → Prop where
  | call (arms : Split "with" rest (target::targets) more)
      (cut : Split "->" more args (yes :: no :: invalid.toList)) :
      Reads ("dispatch" :: tag :: "in" :: rest) ⟨tag,target,targets,.call args yes no invalid⟩
  | tail (arms : Split "->" rest (target::targets) [invalid]) :
      Reads ("taildispatch" :: tag :: "in" :: rest) ⟨tag,target,targets,.tail invalid⟩

private theorem targets {tag ts dest d}
    (read : (do return some (← Dispatch.ofTargets tag ts dest)) = Except.ok (some d)) :
    ∃ t rest, ts = t :: rest ∧ d = ⟨tag,t,rest,dest⟩ := by
  cases ts with
  | nil => contradiction
  | cons f ts => cases read; exact ⟨_,_,rfl,rfl⟩

theorem parse_iff : Dispatch.parse? words = .ok (some d) ↔ Reads words d := by
  constructor
  · unfold Dispatch.parse?
    intro h
    split at h
    · obtain ⟨⟨ts,more⟩,a,h⟩ := bind_iff.mp h
      obtain ⟨⟨args,es⟩,b,h⟩ := bind_iff.mp h
      dsimp only at h
      split at h <;> try contradiction
      all_goals
        obtain ⟨_,_,rfl,rfl⟩ := targets h
        exact .call (splitClause_iff.mp a) (splitClause_iff.mp b)
    · obtain ⟨⟨ts,es⟩,a,h⟩ := bind_iff.mp h
      dsimp only at h
      split at h <;> try contradiction
      obtain ⟨_,_,rfl,rfl⟩ := targets h
      exact .tail (splitClause_iff.mp a)
    · cases h
  · intro h
    cases h with
    | @call rest t ts more args yes no tag invalid a b =>
      simp only [Dispatch.parse?,splitClause_iff.mpr a,bind,Except.bind,splitClause_iff.mpr b]
      cases invalid <;> rfl
    | tail a => simp only [Dispatch.parse?,splitClause_iff.mpr a]; rfl

theorem ordinary (h : ¬Indexed ws) : Dispatch.parse? ws = .ok none := by
  unfold Dispatch.parse?
  split
  · exact (h ⟨_,_,_,rfl,.inl rfl⟩).elim
  · exact (h ⟨_,_,_,rfl,.inr rfl⟩).elim
  · rfl

theorem none_iff : Dispatch.parse? ws = .ok none ↔ ¬Indexed ws := by
  refine ⟨?_,ordinary⟩
  rintro h ⟨_,_,_,rfl,rfl | rfl⟩
  all_goals
    simp only [Dispatch.parse?] at h
    repeat' first
      | contradiction
      | solve | cases h
      | obtain ⟨_,_,h⟩ := bind_iff.mp h
      | split at h

end ViveProofs.CoreSyntax.Dispatch
