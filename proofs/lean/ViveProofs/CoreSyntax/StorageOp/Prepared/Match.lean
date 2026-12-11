-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Reader
import ViveProofs.CoreSyntax.StorageOp.Prepared.Addresses
import Vive.Core.Check.Contract

/-! A call followed by a variant match introduces a private
    result slot. Existing source labels move with their lines. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core
open Result (forIn_inv bind_ok)

private theorem variant (h : Context d) (run : Syntax.Variants.matchValue rs d line name words = .ok q) : Context q := by
  have emitted := Body.matchValue_emits run
  have args := congrArg Proc.args emitted.header
  change q.args = d.args at args
  have bindings := congrArg Bindings emitted.header
  change Bindings q = Bindings d at bindings
  refine ⟨?_,bindings.mpr h.bindings,?_⟩
  · unfold Scope Proc.slots
    rw [args,Authored.variant_locals run]; exact h.slots
  · obtain ⟨new,eq,valid⟩ := emitted.labels
    change Addresses q.labels
    rw [eq]
    exact Addresses.append (fun _ m => Authored.internal (valid _ m).1) h.labels

private theorem appended {d : Proc}
    (run : Syntax.Variants.matchValue rs {d with locals := d.locals ++ [t], body := code} line n args = .ok q)
    (h : Context d) (fresh : Spelling t.name) : Context q := by
  apply variant _ run
  exact ⟨h.slots.args.append (h.slots.locals.add fresh),h.bindings,h.labels⟩

theorem matched (h : Context d) (hit : Check.matchCalls rs s d = .ok (q,values)) : Context q := by
  unfold Check.matchCalls at hit
  split at hit
  · simp only [pure_bind,←Array.forIn_toList] at hit
    obtain ⟨⟨out,_,starts⟩,run,hit⟩ := bind_ok hit
    cases Except.ok.inj hit
    have all : Context out := by
      refine forIn_inv run (fun z => Context z.1) (h.relabel (xs := []) (by simp [Addresses]) #[]) ?_
      intro a _ state t prev step
      simp only at step
      split at step <;> try { cases Except.ok.inj step; exact prev.relabel prev.labels _ }
      obtain ⟨v,calls,step⟩ := bind_ok step
      cases Except.ok.inj step
      obtain calls := Linked.problem_iff.mp calls
      repeat' first
        | obtain ⟨_,_,calls⟩ := bind_ok calls
        | apply appended (d := state.1) calls prev; right; reserved_word "result"
        | simp only at calls
        | split at calls
        | contradiction
    exact all.relabel (Addresses.append all.labels (Addresses.move h.labels (fun i => starts[i]!))) _
  · cases Except.ok.inj hit; exact h

end ViveProofs.CoreSyntax.StorageOp.Prepared
