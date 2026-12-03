-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.ReplayEdits
import Vive.Compiler.Correspondence.Lexical.Borrowed.AccessEffects
import Vive.Compiler.Correspondence.Lexical.Borrowed.Validation

/-! All finite source evaluations have the frame property, including
    refusal and early publication. Synthesized helpers may change
    their own temporary slots. The selected worker's memory changes
    exactly as dictated by the lexical edit sequence. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed
open Writes

def localized (p : Program) (r : Behavior) :=
  ∀ {key d xs m val final}, p key = some d → r key xs m val final →
    Replays (footprint false d.decl.params xs) (footprint true d.decl.params xs) (fun t s => r key xs t val s) m final

private theorem request {p : Program} {d : Definition} {r : Behavior} (calls : localized p r)
    (answer : p.reply r d ctx event m final) :
    Replays (visible false d.decl.params ctx) (visible true d.decl.params ctx) (p.reply r d ctx event) m final := by
  rcases event with ⟨req,args,out⟩
  cases req with
  | foreign _ => cases answer
  | launch g n =>
    obtain ⟨ok,rfl⟩ := answer
    exact .none (fun _ => ⟨ok,rfl⟩)
  | procedure n loans =>
    obtain ⟨k,callee,xs,key,decl,allowed,inputs,run⟩ := answer
    have h := calls decl run
    exact (h.widen (delegated allowed inputs) (delegated allowed inputs)).map
      (fun _ _ ran => ⟨k,callee,xs,key,decl,allowed,inputs,ran⟩)
  | access name op =>
    obtain ⟨allow,b,root,effect⟩ := answer
    refine ⟨changes op b args,authorized allow root,?_,?_⟩
    · exact (exact_edits op b args).trans (congrArg Prod.snd effect)
    intro other same
    refine ⟨allow,b,root,?_⟩
    apply Prod.ext
    · have eq : agree (view b) m other := fun r i h => same r i (readable allow root r i h)
      have answer : (op.apply b m args).1 = out := congrArg Prod.fst effect
      exact (observes op eq).symm.trans answer
    · exact (exact_edits op b args).symm

private theorem body {p : Program} {r : Behavior} (h : localized p r) : localized p (p.activation r) := by
  rintro key defn xs m value final read ⟨d,vs,env,log,found,seen,run,effects⟩
  cases Option.some.inj (found.symm.trans read)
  have given := Formals.given seen
  have trail := Replays.trail effects (fun _ _ _ r => request h r)
  exact (trail.widen (Writes.supplied given) (Writes.supplied given)).map
    (fun _ _ r => ⟨defn,vs,env,log,read,seen,run,r⟩)

theorem Program.tree_local (p : Program) (n : Nat) : localized p (p.tree n) := by
  induction n with
  | zero => rintro _ _ _ _ _ _ _ h; cases h
  | succ k ih => exact body (p := p) (r := p.tree k) ih

theorem Program.locality (p : Program) : localized p p.produces := by
  rintro _ _ _ _ _ _ d ⟨n,ran⟩
  exact (p.tree_local n d ran).map (fun _ _ h => ⟨n,h⟩)

theorem Certificate.locality (c : Certificate p g name target denials) (ran : emits g c.entry.proc policy xs m val final) :
    Replays (footprint false c.entry.profile.params xs) (footprint true c.entry.profile.params xs)
      (fun a b => emits g c.entry.proc policy xs a val b) m final :=
  ((p.serial policy denials).locality c.entry.body (c.emits_iff.mpr ran)).map (fun _ _ h => c.emits_iff.mp h)

theorem Certificate.nominal_locality (c : Certificate p g name target denials false true)
    (domains : c.entry.defn.decl.accepts xs) (ran : emits g c.entry.proc policy xs m val final) :
    Replays (footprint false c.entry.profile.params xs) (footprint true c.entry.profile.params xs)
      (fun a b => emits g c.entry.proc policy xs a val b) m final :=
  ((p.serial policy denials).locality c.entry.body ((c.nominal_iff domains).mpr ran)).map (fun _ _ h => (c.nominal_iff domains).mp h)

end Borrowed

end Vive.Compiler.Correspondence.Lexical
