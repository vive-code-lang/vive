-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
import Vive.Core.Reference.Provider.Interruption.Potential

/-!
# A lexical call to a faulting opaque supplier

The fault supply contains the callee's diagnostic, post-memory
and host state. `Faulted` reaches its exact input through lexical
responses and descents. `InertCallers` checks the suspended cells
of calls to targets in the inferred potential fault set.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

variable {g : Checked} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

abbrev FailureSupply (σ : Type) := String → Slots → Memory → σ → String → Memory → σ → Prop

def Failed (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) : FailureSupply σ :=
  fun name xs m h msg final k => ∃ q, Machine.findProc g name = .ok q ∧ q.decl.nativeLeaf = none ∧
    Provider.Execution g policy oracle (Machine.frame q xs) [] m h (.fault msg) final k

def Faulted (p : Program) (supply : Supply σ) (failed : FailureSupply σ)
    (root : String) (args : Slots) (m : Memory) (h : σ) (msg : String) (final : Memory) (k : σ) :=
  ∃ events focus name xs, Paths.Reach p supply (.start root args m h) events focus (.request (.procedure name) xs) ∧
    p.definition name = none ∧ failed name xs focus.mem focus.host msg final k

def inertAt (names : Typing.Faults.Set) (q : CheckedProc) : Instr → Bool
  | .step (.call name _ cells _) .. =>
    !names.contains name || (List.range q.decl.slots.length).all (fun i => cells.contains i || borrowedOrWord q i)
  | _ => true

def InertCallers (p : Program) (g : Checked) :=
  let names := Typing.Faults.potential g
  ∀ q ∈ g.procs, (p.definition q.decl.name).isSome → q.code.all (inertAt names q) = true

instance : Decidable (InertCallers p g) := by unfold InertCallers; infer_instance

private theorem issue {ctx : Session g σ} (held : Interruption.Observed p ctx (Interruption.Input ctx) events origin)
    (fault : origin.cause = .fault msg) :
    Faulted p (p.environment ctx) (Failed g ctx.policy ctx.oracle) ctx.root ctx.args ctx.mem ctx.host msg origin.mem origin.host := by
  obtain ⟨name,q,eq,none_,found,local_,run⟩ := held.supplier fault
  have req := held.2
  generalize origin.focus = focus at req
  cases req with
  | call req _ _ =>
    cases Marked.Target.procedure.inj eq
    exact ⟨events,_,_,_,⟨held.1,req⟩,none_,q,found,by simpa using local_,run⟩
  | text => cases fault
  | item => cases fault

theorem faulted_iff {ctx : Session g σ} :
    Faulted p (p.environment ctx) (Failed g ctx.policy ctx.oracle) ctx.root ctx.args ctx.mem ctx.host msg final k ↔
      ∃ events origin, Interruption.Observed p ctx (Interruption.Input ctx) events origin ∧
        origin.cause = .fault msg ∧ origin.mem = final ∧ origin.host = k := by
  constructor
  · rintro ⟨ev,focus,name,xs,⟨trail,req⟩,outside,q,found,leaf,run⟩
    refine ⟨ev,⟨focus,.procedure name,xs,.fault msg,final,k⟩,⟨trail,.call req outside ?_⟩,rfl,rfl,rfl⟩
    exact .worker found (by simp [leaf]) (Provider.Interrupted.fault_iff.mpr run)
  · rintro ⟨_,ori,seen,why,rfl,rfl⟩
    exact issue seen why

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
