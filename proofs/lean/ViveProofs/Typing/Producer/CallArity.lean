-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Operands

/-! A call in the ordinary admitted graph has the arity of the
    callee selected by public name, including at suppressed sites. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Check Vive.Core.Typing Diagnostics.Sites
variable {o : Admission.Origin} {s : Path o}

private theorem Qualified.callee (h : Qualified g (.call name ts args ws)) : HasOperands g (.call name ts args ws) :=
  h.resolved.resolve_right (by intro bad; contradiction)

theorem raw_call (ok : o.Produces input mode excluded p) (made : o.Frame q s.candidate)
    (hit : s.candidate.code[(pc : Nat)]? = some (.step (.call n ts args ws) yes no)) :
    HasOperands (env p q.decl plan) (.call n ts args ws) := (raw_operands ok made hit).callee

theorem produced_arity (ok : o.Produces input mode excluded p) (member : q ∈ p.procs)
    (hit : q.code[(pc : Nat)]? = some (.step (.call n ts args ws) y no)) :
    ∃ f, p.findProc? n = some f ∧ ts.length = f.decl.params.length ∧ args.length = f.decl.args.length := by
  obtain ⟨decl,found,app⟩ := (produced_operator (plan := {}) ok member hit).callee.1
  obtain ⟨f,got,rfl⟩ := Option.map_eq_some.mp found
  exact ⟨f,got,app.1,app.2.1⟩

end ViveProofs.Typing.Producer
