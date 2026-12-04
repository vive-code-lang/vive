-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Preservation

/-!
# Source fault equivalence with exact final memory

When the suspended slots at potentially faulting calls are inert,
a fault is a reached lexical request followed by the supplier’s
own fault. The diagnostic, final memory and host state agree.
Both the ordinary replies and the fault supply can be replaced
by extensionally equivalent independent interpretations.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

open FrameOccupancy.Composition (Inputs)
variable {g : Checked} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem Family.fault_contexts (family : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome)
    (inert : InertContexts p g ctx.notes) :
    Faulted p (p.environment ctx) (Failed g ctx.policy ctx.oracle) ctx.root ctx.args ctx.mem ctx.host msg final k ↔
      Provider.Execution g ctx.policy ctx.oracle (Machine.frame ctx.proc ctx.args) [] ctx.mem ctx.host (.fault msg) final k := by
  have live := Paths.initial family own
  rw [faulted_iff]
  constructor
  · rintro ⟨events,origin,cut,why,rfl,rfl⟩
    obtain ⟨ks,match_⟩ := (family.interruptions ctx own).origin_iff.mp cut
    have run := match_.ended
    rw [match_.inertContexts family live inert why,why] at run
    exact Provider.Interrupted.fault_iff.mp run
  · intro run
    obtain ⟨events,origin,ks,cut,eq,host⟩ := (family.interruptions ctx own).unwind_iff.mp run
    refine ⟨events,origin,cut.cut,cut.caused,?_,host⟩
    have same := cut.physical.inertContexts family live inert cut.caused
    simp only [Interruption.Origin.final,cut.caused,Provider.Incident.settle] at same
    exact same.symm.trans eq

theorem Certificate.fault_contexts (cert : Certificate catalog g named root)
    (inputs : Inputs g.records cert.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records))
    (inert : InertContexts cert.source g cert.original.notes) :
    Faulted cert.source (replies cert.source.contracts (External g policy oracle))
      (Failed g policy oracle) root args m h msg final k ↔
        Provider.Execution g policy oracle (Machine.frame cert.worker args) [] m h (.fault msg) final k :=
  cert.family.fault_contexts (cert.session policy inputs supplied m h) cert.included inert

theorem Family.fault_iff (family : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome)
    (inert : InertCallers p g) :
    Faulted p (p.environment ctx) (Failed g ctx.policy ctx.oracle) ctx.root ctx.args ctx.mem ctx.host msg final k ↔
      Provider.Execution g ctx.policy ctx.oracle (Machine.frame ctx.proc ctx.args) [] ctx.mem ctx.host (.fault msg) final k :=
  family.fault_contexts ctx own inert.contexts

theorem Certificate.fault_iff (cert : Certificate catalog g named root)
    (inputs : Inputs g.records cert.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records))
    (inert : InertCallers cert.source g) :
    Faulted cert.source (replies cert.source.contracts (External g policy oracle))
      (Failed g policy oracle) root args m h msg final k ↔
        Provider.Execution g policy oracle (Machine.frame cert.worker args) [] m h (.fault msg) final k :=
  cert.family.fault_iff (cert.session policy inputs supplied m h) cert.included inert

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
