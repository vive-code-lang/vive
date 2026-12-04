-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Policy
import ViveProofs.CoreSyntax.Protocol.Source

/-! In the physical Core portion of a successfully compiled file
    graph, every restricted call has a source-indexed policy site
    in the worker supplied to the configuration pass. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Files statement)
open Diagnostics.Captured (Textual)
open Schemas (marked)

theorem fromFiles_policy {i : Nat} (done : Vive.Compiler.fromFiles files cfg = .ok checked)
    (file : (path,text) ∈ files.texts) (raw : Textual files path text) (unit : files.moduleAt path text = .ok m)
    (mem : d ∈ m.declarations.toList) (form : Physical d.header.words) (hit : d.body[i]? = some ln)
    (words : (statement ln.words).2 = op :: target :: args) (perm : op.startsWith "call.permit[")
    (named : ¬marked '%' target) :
    ∃ ms out program v p, Surface.OrderedModules files ms ∧ m ∈ ms ∧ Vive.Frontend.declarations ms = .ok out ∧
      cfg out.program = .ok program ∧ Vive.Core.check program = .ok checked ∧ p ∈ out.program.procs ∧ p.origin = path ∧
      ∃ w : AuthoredWorker ms v m d p, Nonempty (PolicySite w i ln op target args) := by
  obtain ⟨ms,out,program,order,decl,⟨v,all⟩,configured,ok⟩ := Protocol.fromFiles done
  obtain ⟨_,present,e,find⟩ := all path text file raw
  cases Except.ok.inj (e.symm.trans unit)
  obtain ⟨p,worker,here,⟨w⟩,_⟩ := find d mem form
  exact ⟨ms,out,program,v,p,order,present,decl,configured,ok,worker,here,w,w.policy hit words perm named⟩

end ViveProofs.CoreSyntax.Linked
