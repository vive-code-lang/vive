-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Projection

/-! At every source request of an accepted ordinary worker,
    recover the original invocation, both declaration rewrites,
    the actual allocated call and its solver review. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open Effects (Permit)
open Transport (Direct)

structure Receipt (p : Published raw g d) (src : Line) (ps : List Permit) where
  request : Vive.Source.Invocation
  read : src.content.call? = .ok (some request)
  pc : Nat
  line : Line
  named : p.selected.body[pc]? = some line
  binding : Link p.linked.caller src line
  permits : List Permit
  limit : line.effectLimit = some permits
  result : Transport.Restriction p.worker pc line permits
  continuation : request.edge = result.route.invocation.edge
  grants : request.binding.grants = result.route.invocation.binding.grants
  projected : Corresponds p.linked.caller request result.route.invocation ps permits

theorem Published.receipt {pc : Nat} (p : Published raw g d) (at_ : d.body[pc]? = some src)
    (direct : Direct src) (limit : src.effectLimit = some ps) : Nonempty (Receipt p src ps) := by
  obtain ⟨i,ln,hit,⟨link⟩⟩ := p.linked.row at_ direct
  obtain ⟨r⟩ := p.worker.route hit (link.direct direct)
  obtain ⟨v,qs,read,edge,grants,limits,project⟩ := link.policy direct limit r.read
  obtain ⟨review⟩ := p.worker.reviewed _ (findDecl?_member p.worker.lookup).1 _ _ _ _ (r.limited limits)
  exact ⟨⟨v,read,i,ln,hit,link,qs,limits,⟨r,review⟩,edge,grants,project⟩⟩

theorem Receipt.location (r : Receipt p src ps) : r.result.route.row.location = src.location :=
  r.result.route.location.trans r.binding.location

theorem Receipt.resources {p : Published raw g d} (r : Receipt p src ps) (mono : d.params = []) :
    Resources r.result.review.trace.ctx r.result.review.app r.permits :=
  (r.result.review.concrete (p.identity.2.trans mono)).resources

theorem Receipt.written (r : Receipt p src ps) (spelled : r.request.binding.operands = some names) :
    Related names r.result.route.choice.inputs ps r.permits := by
  obtain ⟨args,encoded,link⟩ := r.projected.written spelled
  have set_ := inputs_eq r.result.route.choice.bound
  simp only [select,encoded,Option.getD_some] at set_
  rwa [←set_]

theorem checked (ok : Vive.Core.check raw = .ok g) (mem : d ∈ raw.procs) (eligible : Eligible d)
    {pc : Nat} (at_ : d.body[pc]? = some src) (direct : Direct src) (limit : src.effectLimit = some ps) :
    ∃ p : Published raw g d, Nonempty (Receipt p src ps) := by
  obtain ⟨p⟩ := publish ok mem eligible
  exact ⟨p,p.receipt at_ direct limit⟩

end ViveProofs.CoreSyntax.Policy.Binding
