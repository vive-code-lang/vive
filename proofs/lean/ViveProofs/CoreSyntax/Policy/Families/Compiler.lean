-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Families.Call
import ViveProofs.CoreSyntax.Policy.Binding.Compiler
import ViveProofs.CoreSyntax.Policy.Binding.Operands

/-! Every physical procedure in the ordinary compiler's source
    inventory has a checked implementation. An open floating
    family contributes both widths. They start with one lexical
    policy and each gives its own concrete resource review. -/
namespace ViveProofs.CoreSyntax.Policy.Families
open Vive.Core
open Vive.IEEE (Precision)
open Vive.Source (statement)
open CoreSyntax.Linked (AuthoredWorker PolicySite FileWorker)
open Binding (sourceArgs Layout)

def Implemented (program : Program) (g : Checked) (source : Proc) :=
  if source.floatFamily then Nonempty (Pair program g source) else Nonempty (Binding.Published program g source)

theorem implemented (ok : Vive.Core.check raw = .ok g) (member : d ∈ raw.procs)
    (body : d.byteMap = none ∧ Transport.Ordinary d) : Implemented raw g d := by
  unfold Implemented
  split
  · exact pair ok member body.1 body.2 (by assumption)
  · exact Binding.publish ok member ⟨body.1,body.2,.inl (Bool.eq_false_iff.mpr (by assumption))⟩

theorem checked (source : Binding.Worker ms ds g m d) (input : Vive.Core.check ds.program = .ok g) :
    Implemented ds.program g source.source := implemented input source.member (Binding.ordinary source.authored)

theorem Pair.site {w : AuthoredWorker ms v m d p} (pub : Pair raw graph p) (s : PolicySite w i ln op target args) (width : Precision) :
    Nonempty (Receipt pub width s.emitted s.policy) := pub.call width s.present (Binding.direct s) s.policy_eq

theorem Pair.physical {w : AuthoredWorker ms v m d p} (pub : Pair raw graph p)
    (file : FileWorker text path w) {i : Nat} (at_ : file.lexical.raw.body[i]? = some ln)
    (shape : (statement ln.words).2 = op :: target :: args) (limited : op.startsWith "call.permit[") :
    ∃ row dst, Diagnostics.Captured.Row ln row ∧ ∃ s : PolicySite w i row op dst args,
      ∀ width, Nonempty (Receipt pub width s.emitted s.policy) := by
  obtain ⟨row,dst,same,⟨s⟩⟩ := file.policy at_ shape limited
  exact ⟨row,dst,same,s,pub.site s⟩

def Reviews {w : AuthoredWorker ms v m d p} (raw : Program) (g : Checked) (site : PolicySite w i ln op dst args) :=
  if p.floatFamily then ∃ pub : Pair raw g p, ∀ width : Precision, Nonempty (Receipt pub width site.emitted site.policy)
  else ∃ pub : Binding.Published raw g p, Nonempty (Binding.Receipt pub site.emitted site.policy)

theorem Implemented.reviews {w : AuthoredWorker ms v m d p} (ok : Implemented raw g p)
    (site : PolicySite w i ln op dst args) : Reviews raw g site := by
  unfold Implemented at ok
  unfold Reviews
  by_cases fp : p.floatFamily <;> simp only [fp,↓reduceIte] at ok ⊢
  · obtain ⟨pair⟩ := ok
    exact ⟨pair,pair.site site⟩
  · obtain ⟨pub⟩ := ok
    exact ⟨pub,pub.site site⟩

theorem Implemented.physical {w : AuthoredWorker ms v m d p} (ok : Implemented raw g p)
    (file : FileWorker text path w) {i : Nat} (at_ : file.lexical.raw.body[i]? = some ln)
    (shape : (statement ln.words).2 = op :: target :: args) (limited : op.startsWith "call.permit[") :
    ∃ row dst, Diagnostics.Captured.Row ln row ∧ ∃ s : PolicySite w i row op dst args, Reviews raw g s := by
  obtain ⟨row,dst,same,⟨s⟩⟩ := file.policy at_ shape limited
  exact ⟨row,dst,same,s,ok.reviews s⟩

theorem Receipt.checked {w : AuthoredWorker ms v m d p} {pub : Pair raw graph p}
    {site : PolicySite w i originalLine op dst args} (r : Receipt pub width site.emitted site.policy) :
    ∃ l : Layout (sourceArgs site) r.result.route.choice.inputs r.request.binding.operands.isSome site.policy r.permits,
      Resources r.result.review.trace.ctx r.result.review.app (Binding.permissions l.count site.policy) := by
  have shape := site.bound r.read
  have header := congrArg Proc.args site.scope
  change (Call.Forwarding.atLine site.previous).args = p.args at header
  have eq : r.request.binding.operands.getD (Binding.offered p) = sourceArgs site := by
    rw [Binding.lexical w]
    simp only [sourceArgs,Call.Forwarding.formals,header] at *
    exact shape.2
  have grant := r.authority
  rwa [eq] at grant

end ViveProofs.CoreSyntax.Policy.Families
