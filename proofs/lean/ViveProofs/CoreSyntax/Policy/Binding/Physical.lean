-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Receipt
import ViveProofs.CoreSyntax.Linked.FileWorker

/-! A restricted call in an authored physical procedure yields the
    exact solver review for its final checked call. Imported targets,
    frame groups, scalar writebacks and exclusive inputs each retain
    their own correspondence with the source request. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core (Proc Checked)
open Vive.Source (statement)
open CoreSyntax.Linked (AuthoredWorker PolicySite FileWorker)
open Call.Forwarding (atLine inputs actual formals)

theorem ordinary (w : AuthoredWorker ms v m d p) : p.byteMap = none ∧ Transport.Ordinary p := by
  obtain ⟨_,h,contract,_,eq⟩ := w.typed.header
  have flags : (Body.header p).byteMap = none ∧ Transport.Ordinary (Body.header p) := by
    rw [eq,contract.result]
    exact ⟨rfl,rfl⟩
  exact flags

theorem eligible {w : AuthoredWorker ms v m d p} (shape : Single p) : Eligible p :=
  ⟨(ordinary w).1,(ordinary w).2,shape⟩

theorem direct {w : AuthoredWorker ms v m d p} (site : PolicySite w i ln op target args) :
    Transport.Direct site.emitted := by
  obtain ⟨ws,⟨_,eq,_⟩ | ⟨_,eq⟩,_⟩ := site.operands
  · exact .text eq
  · exact .call eq

theorem Published.site {w : AuthoredWorker ms v m d p} (out : Published raw graph p) (site : PolicySite w i ln op target args) :
    Nonempty (Receipt out site.emitted site.policy) := out.receipt site.present (direct site) site.policy_eq

theorem Published.physical {w : AuthoredWorker ms v m d p} (out : Published raw graph p)
    (file : FileWorker text path w) {i : Nat} (at_ : file.lexical.raw.body[i]? = some ln)
    (shape : (statement ln.words).2 = op :: target :: args) (limited : op.startsWith "call.permit[") :
    ∃ row dst, Diagnostics.Captured.Row ln row ∧ ∃ site : PolicySite w i row op dst args,
      Nonempty (Receipt out site.emitted site.policy) := by
  obtain ⟨row,dst,same,⟨s⟩⟩ := file.policy at_ shape limited
  exact ⟨row,dst,same,s,out.site s⟩

def sourceArgs {w : AuthoredWorker ms v m d p} (site : PolicySite w i row op dst args) :=
  (inputs (atLine site.previous) site.slots).map (actual dst (atLine site.previous).body.size)

theorem Receipt.requested {w : AuthoredWorker ms v m d p} {out : Published raw g p}
    {site : PolicySite w i row op dst args} (r : Receipt out site.emitted site.policy) :
    r.request.target = dst ∧ r.request.binding.operands.getD (formals p) = sourceArgs site := by
  have bound := site.bound r.read
  have head := congrArg Proc.args site.scope
  change (atLine site.previous).args = p.args at head
  simpa only [formals,sourceArgs,head] using bound

theorem Receipt.explicit {w : AuthoredWorker ms v m d p} {out : Published raw g p}
    {site : PolicySite w i row op dst args} (r : Receipt out site.emitted site.policy)
    (provided : r.request.binding.operands.isSome) :
    Related (sourceArgs site) r.result.route.choice.inputs site.policy r.permits := by
  obtain ⟨xs,eq⟩ := Option.isSome_iff_exists.mp provided
  rw [←r.requested.2,eq]
  exact r.written eq

end ViveProofs.CoreSyntax.Policy.Binding
