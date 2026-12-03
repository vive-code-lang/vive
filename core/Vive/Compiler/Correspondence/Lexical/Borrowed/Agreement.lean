-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Members
import Vive.Compiler.Correspondence.Lexical.Borrowed.Congruence

/-! A source behavior bounds the permitted executions of the named
    members. Other local procedures can be unfolded. Once every
    member realizes the behavior, calls in a verified body agree
    with the corresponding source requests in both directions. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core Core.Reference Region.Reference

def Family.bounded (b : Family) (policy : RunPolicy) (oracle : Provider.Oracle σ) (behavior : Behavior) :=
  Nested.closed b.graph policy oracle (b.restrict behavior)

theorem Family.bounded_mono {b : Family} (h : includes r s) :
    entails (b.bounded policy oracle r) (b.bounded policy oracle s) := by
  intro f m a ret out z x
  exact Nested.mono (Family.restrict_mono h) x

theorem Family.transparent {b : Family} : Routes.Transparent b.routes b.graph policy oracle (b.bounded policy oracle r) := by
  apply Routes.transparent Nested.decompose
  intro f m a ret s z fresh call
  refine Nested.compose ?_ call
  rintro key v xs _ rfl
  apply False.elim
  apply fresh
  change v.proc.decl.name ∈ b.members.map b.symbol
  rw [Routes.memberName v.selected]
  exact List.mem_map.mpr ⟨_,v.listed,rfl⟩

theorem Family.Closed.agree {b : Family} (ok : b.Closed) (permit : b.program.agrees policy b.denials)
    (equiv : congruent r) (lower : b.offers (b.bounded policy oracle r) r) :
    Agreement (b.imports d) b.graph policy oracle (b.bounded policy oracle r) (keepHost (b.program.reply r d ctx)) ctx where
  exits := fun imp ran => by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ok.imported imp
    exact Routes.returned Nested.runs ran
  routes := b.transparent
  runs := Nested.runs
  launch := by
    intro _ g n v a z
    change b.program.grant = _ at permit
    cases a; cases z
    simp [keepHost,Program.reply,permit,Family.imports,and_assoc]
  access := by
    intro name op v args a z value permit held
    change d.decl.params.access name op = true at permit
    simp [keepHost,Program.reply,permit,held]
  produce := by
    rintro key sig ws logical args ⟨mem,host⟩ value ⟨final,last⟩ imp prep sameArgs ⟨src,same⟩
    change last = host at same
    subst last
    obtain ⟨n,ls,k,rfl,found,m,allowed,rfl⟩ := ok.imported imp
    obtain ⟨slots,run,out⟩ := lower m (host := host) (equiv sameArgs ((m.reply found allowed prep).mp src))
    exact ⟨slots,.internal m.selected m.internal run,out⟩
  observe := by
    intro key sig ws logical args a stop z imp prep sameArgs ran
    obtain ⟨n,ls,k,rfl,found,m,allowed,rfl⟩ := ok.imported imp
    obtain ⟨_,_,seen⟩ := Formals.provided prep
    obtain ⟨_,same,_⟩ := sameArgs.formals seen
    obtain ⟨value,slots,src,same,rfl,out⟩ := m.invoked Nested.holds (Option.isSome_iff_exists.mpr ⟨_,same⟩) ran
    exact ⟨value,slots,⟨(m.reply found allowed prep).mpr (equiv sameArgs.symm src),same⟩,rfl,out⟩

end Vive.Compiler.Correspondence.Lexical.Borrowed
