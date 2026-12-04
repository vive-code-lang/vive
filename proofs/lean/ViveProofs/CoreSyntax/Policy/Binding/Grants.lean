-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Compiler
import ViveProofs.CoreSyntax.Policy.Transport.Payload

/-! An issued call retains the requested grants across provider
    selection, child-window forwarding, operand preparation and
    policy review. The route includes the final allocated PC. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open Vive.Source (Invocation)
open Vive.Core.Parallel.Grant (requested)
open Transport (OrdinaryExit)

structure Selector (p : Published raw g d) (src : Line) (request : Invocation) where
  pc : Nat
  line : Line
  named : p.selected.body[pc]? = some line
  binding : Link p.linked.caller src line
  route : Transport.Route p.worker.path p.worker.proc pc line
  continuation : route.invocation.edge = request.edge
  grants : requested p.worker.proc route.pc = request.binding.grants

theorem Selector.location (s : Selector p src inv) : s.route.row.location = src.location :=
  s.route.location.trans s.binding.location

theorem Published.selectors {pc : Nat} (p : Published raw g d) (input : d.body[pc]? = some src)
    (read : src.content.call? = .ok (some inv)) (cont : OrdinaryExit inv.edge) : Nonempty (Selector p src inv) := by
  obtain ⟨i,ln,hit,⟨link⟩⟩ := p.linked.row input (called read)
  obtain ⟨r⟩ := p.worker.route hit (link.direct (called read))
  obtain ⟨v,call_,edge,grants⟩ := link.original read
  have eq := Option.some.inj (Except.ok.inj (call_.symm.trans r.read))
  subst v
  exact ⟨⟨i,ln,hit,link,r,edge,(r.claims (by rwa [edge])).trans grants⟩⟩

end ViveProofs.CoreSyntax.Policy.Binding
