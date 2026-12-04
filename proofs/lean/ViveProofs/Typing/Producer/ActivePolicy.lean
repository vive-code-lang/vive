-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Programs
import ViveProofs.Typing.Producer.SharedInputs
import ViveProofs.Typing.Producer.Protocol

/-! Recover permissions, shared inputs and grants from the production
    checks using the least fault policy for the inferred frame table. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Reference.Typed (Monomorphic)

theorem IssuedPolicy.of_supplied (permits : Requirements.Supplied p n names)
    (chosen : Faults.collect p n = .ok n.faulty) (grants : Protocol.Granted p n.faulty)
    (shared : Contracts.Shares p n.active (sharedInputs p n.plan))
    (types : ∀ q ∈ p.procs, Interface p n.plan q) : IssuedPolicy p n := by
  obtain ⟨faults,rights⟩ := permits.least chosen
  exact ⟨rights,shared,faults,fun _ => grants,types⟩

theorem check_policy (checked : Vive.Core.check input = .ok p) (mono : Monomorphic p)
    (plain : Admission.Ordinary p) (uses_ : Requirements.needsInference p)
    (suppliers : Requirements.External p) (seen : Requirements.Visits p n)
    (chosen : Faults.collect p n = .ok n.faulty) : IssuedPolicy p n := by
  obtain ⟨_,provided⟩ := check_supplied checked plain uses_ suppliers seen
  exact .of_supplied provided chosen
    ((Protocol.admitted checked plain).active chosen seen suppliers.callback (check_visible_faults checked n))
    (check_shares checked mono plain seen) (fun _ mem => check_interface checked mem _)

/-- With principal bodies available, choose the least policy from those
    bodies and assemble the independent typing annotation. -/
theorem check_implicit_active (checked : Vive.Core.check input = .ok p) (mono : Monomorphic p)
    (plain : Admission.Ordinary p) (uses_ : Requirements.needsInference p)
    (suppliers : Requirements.External p) (bodies : Bodies p (CallFrame.infer p))
    (member : q ∈ p.procs) (impl : body q) :
    ∃ n, Implicit p q.decl.name (CallFrame.infer p) n := by
  obtain ⟨table,ctx⟩ := bodies.contexts
  let seed : Notes := {plan := CallFrame.infer p,frames := table}
  obtain ⟨s,ran⟩ := Faults.terminates p seed
  let n := {seed with faulty := s}
  have distinct := check_unique checked
  have known : Packages.WorkerLookup.Exact p := fun _ m => findDecl?_named distinct m
  have visits := Protocol.visits (n := n) ctx known
  have authority := check_policy checked mono plain uses_ suppliers visits ran
  exact authority.implicit ctx bodies (CallFrame.inferred_valid p) (admitted_nominal checked) distinct
    ⟨q,known q member,impl⟩

end ViveProofs.Typing.Producer

