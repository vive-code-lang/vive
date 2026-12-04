-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Members
import Vive.Compiler.Correspondence.Lexical.Borrowed.Congruence

/-! A source behavior bounds the permitted executions of the named
    members. Other local procedures can be unfolded. Once every
    member realizes the behavior, calls in a verified body agree
    with the corresponding source requests in both directions. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core Core.Reference Region.Reference

def Family.bounded (b : Family enabled arbiter) (policy : RunPolicy) (oracle : Provider.Oracle σ) (behavior : Behavior (World σ)) :=
  Nested.closed b.graph policy oracle (b.restrict behavior)

theorem Family.bounded_mono {b : Family enabled arbiter} {oracle : Provider.Oracle σ} {r s : Behavior (World σ)} (h : includes r s) :
    entails (b.bounded policy oracle r) (b.bounded policy oracle s) := by
  intro f m a ret out z x
  exact Nested.mono (Family.restrict_mono h) x

theorem Family.transparent {b : Family enabled arbiter} : Routes.Transparent b.routes b.graph policy oracle (b.bounded policy oracle r) := by
  apply Routes.transparent Nested.decompose
  intro f m a ret s z fresh call
  refine Nested.compose ?_ call
  rintro key _ v xs _ _ rfl
  apply False.elim
  apply fresh
  change v.proc.decl.name ∈ b.members.map b.symbol
  rw [Routes.memberName v.selected]
  exact List.mem_map.mpr ⟨_,v.listed,rfl⟩

theorem Family.Closed.agree {b : Family enabled arbiter} {oracle : Provider.Oracle σ} {r : Behavior (World σ)} (ok : b.Closed) (host : b.admits oracle) (permit : b.program.agrees policy b.denials)
    (equiv : congruent r) (lower : b.offers (b.bounded policy oracle r) r) :
    Agreement (b.imports d) b.graph policy oracle (b.bounded policy oracle r) ((b.model oracle).reply r d ctx) ctx where
  native := by
    cases enabled with
    | false => intro _ _ h; cases h
    | true =>
      intro name hdr key
      apply HostFrame.dispatch ((Launch.supplies.rest host) rfl) _ ?_ (HostFrame.public_service key).1
      intro f args v a z
      simp [Program.reply,Channel.host]
  exits := fun imp ran => by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ok.imported imp
    exact Routes.returned Nested.runs ran
  routes := b.transparent
  runs := Nested.runs
  signals := Listening.none
  controller := Launch.supplies.offers host
  launch := by
    intro _ g n v a z
    change b.program.grant = _ at permit
    cases a; cases z
    simp [Program.reply,Family.model,Program.on,permit,Family.imports,Channel.host]
  access := by
    intro name op v args a z value permit held
    change d.decl.params.access name op = true at permit
    rcases a with ⟨m,x⟩; rcases z with ⟨s,b⟩
    simp [Program.reply,permit,held]
    exact Channel.host_perform
  produce := by
    rintro key sig ws logical args ⟨mem,x⟩ value ⟨final,z⟩ imp prep sameArgs domains src
    obtain ⟨n,ls,k,rfl,found,m,allowed,rfl⟩ := ok.imported imp
    obtain ⟨slots,run,out⟩ := lower m domains (equiv sameArgs ((m.reply oracle found allowed prep).mp src))
    exact ⟨slots,.internal m.selected m.internal run,out⟩
  observe := by
    intro key sig ws logical args a stop z imp prep sameArgs domains ran
    obtain ⟨n,ls,k,rfl,found,m,allowed,rfl⟩ := ok.imported imp
    obtain ⟨_,_,seen⟩ := Formals.provided prep
    obtain ⟨_,same,_⟩ := sameArgs.formals seen
    obtain ⟨value,slots,src,rfl,out⟩ := m.invoked Nested.holds (Option.isSome_iff_exists.mpr ⟨_,same⟩) domains ran
    exact ⟨value,slots,(m.reply oracle found allowed prep).mpr (equiv sameArgs.symm src),rfl,out⟩

end Vive.Compiler.Correspondence.Lexical.Borrowed
