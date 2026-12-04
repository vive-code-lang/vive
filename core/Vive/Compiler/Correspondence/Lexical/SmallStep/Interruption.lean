-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Listening
import Vive.Compiler.Correspondence.Lexical.SmallStep.Validation
import Vive.Compiler.Correspondence.Lexical.SmallStep.Reports

/-! The selected worker and its lexical declaration expose the same
    prepared native calls throughout every finite prefix. Their
    supplied argument slots, memory and host state agree before
    any response, including when the provider cannot respond. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
namespace Requested
open Core Core.Reference
open Region.Reference (World Local activation actual)
variable {b : Borrowed.Family enabled arbiter} {policy : RunPolicy} {oracle : Provider.Oracle σ} {watch : Watcher σ}

private theorem agreement (ok : b.Closed) (host : b.admits oracle) (grant : b.program.agrees policy b.denials)
    (u : Activation) : Agreement (b.imports u.local_) b.graph policy oracle (actual b.graph policy oracle)
      (Intent.supply (b.model oracle) u) u.roots := by
  have eq : b.bounded policy oracle (b.model oracle).produces = actual b.graph policy oracle := by
    funext f m a stop out z
    apply propext
    exact ⟨Nested.runs,fun ran => ⟨_,ran,fun r => r,ok.correct host grant,Region.Reference.actual_activated⟩⟩
  rw [←eq]
  exact ok.agree host grant (Borrowed.Program.congr (b.model oracle)) (ok.total host grant)

theorem corresponds (ok : b.Closed) (host : b.admits oracle) (grant : b.program.agrees policy b.denials) (n : Nat) :
    Corresponding b policy oracle watch n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro key plan m xs words roots allowed read w
    let site : Activation := ⟨m.defn,roots⟩
    let probe := active b policy oracle watch n site
    let e : Listener Activation probe.focus (Intent.supply (b.model oracle) site) :=
      ⟨site,Intent.mark (b.model oracle) (intercept arbiter watch) n,Intent.supply (b.model oracle),rfl,rfl⟩
    let connect := (agreement ok host grant site).listen (monitor ok host ih site)
    obtain ⟨mem,h⟩ := w
    have init := m.valid.initial (graph := b.graph) (policy := policy) (m := mem) (host := h)
      (Borrowed.Formals.given read) allowed
    have found : (b.model oracle) key = some m.defn := m.body
    simp only [Intent.finds,SmallStep.start,found,read]
    rw [Finds.located]
    exact m.valid.sound.notices connect e init

theorem equivalent (ok : b.Closed) (host : b.admits oracle) (grant : b.program.agrees policy b.denials)
    (m : Borrowed.Member b key plan) (valid : m.profile.accepts xs) (args : Borrowed.aligned m.proc xs) :
    Intent.seeks (b.model oracle) (intercept arbiter watch) key xs (mem,h) ↔
      Possible b.graph policy oracle watch (.next (m.frame xs) [] mem,h) := by
  obtain ⟨⟨words,ctx⟩,read⟩ := Option.isSome_iff_exists.mp (m.valid.carriers.aligned.mpr args)
  rw [Intent.possible,Possible.located (names := declared b) (by rfl)]
  exact exists_congr fun n => corresponds ok host grant n m valid read (mem,h)

theorem selected (c : Borrowed.Certificate p g name target denials enabled nominal format arbiter) (input : Inputs c xs)
    (host : Launch.supplies g arbiter (enabled → HostFrame.conforms g oracle)) :
    Intent.seeks ((p.serial policy denials).on (.host enabled oracle arbiter)) (intercept arbiter watch) name xs (mem,h) ↔
      Possible g policy oracle watch (.next (Borrowed.start c.entry.proc xs (resultWidth c.entry.proc)) [] mem,h) := by
  rw [c.entry.valid.abi.width]
  exact equivalent (c.closed.serial policy) host rfl (c.entry.serial policy) input.fits input.1

theorem prefix_iff (c : Borrowed.Certificate p g name target denials enabled nominal format arbiter) (input : Inputs c xs)
    (host : Launch.supplies g arbiter (enabled → HostFrame.conforms g oracle)) :
    Intent.seeks ((p.serial policy denials).on (.host enabled oracle arbiter)) (intercept arbiter watch) name xs (mem,h) ↔
      Pending g policy oracle watch c.entry.proc (Borrowed.callArgs xs (resultWidth c.entry.proc)) mem h :=
  (selected c input host).trans Possible.prefix_

end Requested

end SmallStep

end Vive.Compiler.Correspondence.Lexical
