-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Instances.Machine
import Vive.Compiler.Correspondence.Link.Instances.Reverse
import Vive.Core.Reference.Provider.Invocation

/-! The same provider can supply either program's requests. Its
state may include arbitrary histories of calls and responses. -/
namespace Vive.Compiler.Correspondence.Link.Instances
open Core Reference Reference.Machine

theorem Valid.provider_step (valid : Valid p q keys) (cur : Active keys f g) (saved : Stack keys ks ls)
    (ran : Provider.Step p policy oracle f ks mem state left final) :
    ∃ right, Provider.Step q policy oracle g ls mem state right final ∧ Effect p keys (.ok left) (.ok right) := by
  cases ran with
  | ordinary ran =>
    have h := valid.advance (policy := policy) (mem := mem) cur saved
    rw [ran] at h
    cases right : Machine.advance q policy g ls mem <;> rw [right] at h
    · cases h
    · exact ⟨_,.ordinary right,h⟩
  | foreign call =>
    cases cur with
    | @here a b pc slots h =>
      cases call with
      | dispatch site prepared resolved native observed =>
        dsimp only at site
        cases h.body.point pc with
        | same _ plain _ => rw [site] at plain; contradiction
        | @invoke n ts args windows yes no other ts' first second member =>
          cases first.symm.trans site
          obtain ⟨l,r,source,moved,same⟩ := valid _ (h.callees _ member)
          dsimp only at source moved
          simp only [findProc,source,Except.ok.injEq] at resolved
          subst l
          refine ⟨_,.foreign (.dispatch second prepared (by simp only [findProc,moved]) (same.body.1.symm.trans native) observed),?_⟩
          exact .next (.here h) saved

theorem Valid.execution (valid : Valid p q keys) (cur : Active keys f g) (saved : Stack keys ks ls)
    (ran : Provider.Execution p policy oracle f ks mem state result out final) :
    Provider.Execution q policy oracle g ls mem state result out final := by
  induction ran generalizing g ls with
  | stop last =>
    obtain ⟨_,other,pair⟩ := valid.provider_step cur saved last
    cases pair
    exact .stop other
  | next first _ ih =>
    obtain ⟨_,other,pair⟩ := valid.provider_step cur saved first
    cases pair with
    | next head tail => exact .next other (ih head tail)

theorem Certificate.execution_iff (cert : Certificate p q key) (source : p.findProc? key.1 = some a)
    (target : q.findProc? key.2 = some b) :
    Provider.Execution p policy oracle (frame a args) [] mem state result out final ↔
      Provider.Execution q policy oracle (frame b args) [] mem state result out final := by
  have pair := cert.bodies source target
  exact ⟨cert.valid.execution (.enter pair _) .nil,cert.valid.reverse.execution (.enter pair.reverse _) .nil⟩

theorem Certificate.invocation_iff (cert : Certificate p q key) (source : p.findProc? key.1 = some a)
    (target : q.findProc? key.2 = some b) :
    Provider.Invocation p policy oracle a args mem state result out final ↔
      Provider.Invocation q policy oracle b args mem state result out final := by
  unfold Provider.Invocation
  rw [(cert.bodies source target).body.1]
  cases b.decl.nativeLeaf
  · exact cert.execution_iff source target
  · rfl

end Vive.Compiler.Correspondence.Link.Instances
