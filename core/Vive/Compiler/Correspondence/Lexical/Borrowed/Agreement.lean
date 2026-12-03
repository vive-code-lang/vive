-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Members

/-! Each offered call may have a lower and an upper source contract.
    The upper contract accounts for every actual callee execution.
    The lower contract provides a callee for a requested source run.
    Both use the same primitive operations on the current byte memory. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core Core.Reference Region.Reference

private def Offered (b : Family) (d : Definition) (ctx : Roots) (oracle : Provider.Oracle σ) (calls : Contract σ) :
    Responses σ := fun e a z =>
  ∃ sig args, b.imports d e.request = some sig ∧ sig.params.provide ctx e.request e.args = some args ∧ ∃ slots,
    Invoked b.graph oracle calls sig.symbol (callArgs args sig.result.width) a (.returned e.answer.isSome slots) z ∧
      output sig args e.answer slots

private theorem Offered.use {b : Family} (h : Offered b d ctx oracle calls e a z)
    (imp : b.imports d e.request = some sig) (src : sig.params.provide ctx e.request e.args = some args) :
    ∃ slots, Invoked b.graph oracle calls sig.symbol (callArgs args sig.result.width) a (.returned e.answer.isSome slots) z ∧
      output sig args e.answer slots := by
  obtain ⟨_,_,member,inputs,ran⟩ := h
  cases Option.some.inj (member.symm.trans imp)
  cases Option.some.inj (inputs.symm.trans src)
  exact ran

def Family.accepts (b : Family) (d : Definition) (ctx : Roots) (oracle : Provider.Oracle σ)
    (calls : Contract σ) (r : Behavior) : Responses σ := fun e a z =>
  keepHost (b.program.reply r d ctx) e a z ∨
    (keepHost (b.program.reply b.program.produces d ctx) e a z ∧ Offered b d ctx oracle calls e a z)

theorem Family.estimates {b : Family} (h : includes r b.program.produces) :
    Region.Refines (b.accepts d ctx oracle calls r) (keepHost (b.program.reply b.program.produces d ctx)) := by
  rintro _ _ _ (src|⟨src,_⟩)
  · exact ⟨Program.forward h src.1,src.2⟩
  · exact src

theorem Family.Closed.agree {b : Family} (ok : b.Closed) (permit : b.program.agrees policy) (runs : entails calls (actual b.graph policy oracle))
    (routes : Routes.Transparent b.routes b.graph policy oracle calls)
    (upper : entails calls b.correct) (lower : b.offers calls r) :
    Agreement (b.imports d) b.graph policy oracle calls (b.accepts d ctx oracle calls r) ctx where
  exits := fun imp ran => by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := ok.imported imp
    exact Routes.returned runs ran
  routes := routes
  runs := runs
  launch := by
    intro _ g n v a z
    change b.program.grant = _ at permit
    cases a; cases z
    simp [Family.accepts,keepHost,Program.reply,permit,Offered,Family.imports,and_assoc]
  access := by
    intro name op v args a z value held
    simp [Family.accepts,keepHost,Program.reply,held,Offered,Family.imports]
  produce := by
    rintro key sig ws args ⟨mem,host⟩ value ⟨final,last⟩ imp prep (⟨src,same⟩|⟨_,seen⟩)
    · change last = host at same; subst last
      obtain ⟨n,ls,k,rfl,found,m,rfl⟩ := ok.imported imp
      obtain ⟨slots,run,out⟩ := lower m (host := host) ((m.reply found prep).mp src)
      exact ⟨slots,.internal m.selected m.internal run,out⟩
    · exact seen.use imp prep
  observe := by
    intro key sig ws args a stop z imp prep ran
    obtain ⟨n,ls,k,rfl,found,m,rfl⟩ := ok.imported imp
    obtain ⟨_,_,seen⟩ := Formals.provided prep
    obtain ⟨value,slots,src,same,rfl,out⟩ := m.invoked upper (Option.isSome_iff_exists.mpr ⟨_,seen⟩) ran
    exact ⟨value,slots,.inr ⟨⟨(m.reply found prep).mpr src,same⟩,m.profile,args,imp,prep,slots,ran,out⟩,rfl,out⟩

end Vive.Compiler.Correspondence.Lexical.Borrowed
