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
  exact ⟨rights,shares_active shared,faults,fun _ => grants,types⟩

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

theorem inferred_positions (r : Requirements.Inference p inst seeds table)
    (headers : ∀ q ∈ p.procs, Requirements.Header p.records q)
    (types : ∀ q ∈ p.procs, Signature (env p q.decl plan)) (nominal : Typing.Nominals.Admitted p.records)
    (member : q ∈ p.procs) (impl : body q) : PositionPermissions (env p q.decl plan) q.code := by
  let g := env p q.decl plan
  obtain ⟨_,_,closed,allowed⟩ := Requirements.authorizes nominal (declaredUses g)
    (fun _ h => r.declarations member (headers _ member) h)
  have secure : Protects g := fun _ => closed.protects allowed
  have calls : Headers g := by
    intro n d found
    obtain ⟨target,hit,rfl⟩ := Option.map_eq_some.mp found
    exact types _ (findDecl?_member hit).1
  refine ⟨secure,fun pc op y no live hit => decide_eq_true ⟨calls.atOp op,?_⟩⟩
  have local_ : q.LocalBody := by simpa [CheckedProc.LocalBody,body] using impl
  let basis : Notes := {}
  have unblocked : Requirements.Covers r.ctx q.decl.name (fun n _ => basis.faulty.contains n) (.step op y no) := by
    simp [Requirements.Covers,basis]
  obtain ⟨_,_,localPs,permitted_⟩ := Requirements.authorizes nominal (usedBy g op)
    (fun _ h => r.needs member local_ live hit unblocked (primitive_needs g basis q pc h))
  exact localPs.noScopedCopies permitted_

theorem check_inspectable (checked : Vive.Core.check input = .ok p)
    (plain : Admission.Ordinary p) (uses_ : Requirements.needsInference p)
    (suppliers : Requirements.External p)
    (member : q ∈ p.procs) (impl : body q) (sites : InspectedBody p q plan) : Inspectable p q plan := by
  obtain ⟨o,src⟩ := check_bodies checked
  obtain ⟨_,⟨r⟩⟩ := check_inference checked plain uses_
  have signature_ := check_signatures checked
  refine ⟨sites,.inr (.inr ⟨signature_ q member plan,(admitted_nominal checked).fields⟩),?_⟩
  exact inferred_positions r (suppliers.headers src) (fun _ m => signature_ _ m plan) (check_nominals checked) member impl

theorem check_certified_active (checked : Vive.Core.check input = .ok p) (mono : Monomorphic p)
    (plain : Admission.Ordinary p) (uses_ : Requirements.needsInference p)
    (suppliers : Requirements.External p)
    (sites : ∀ q ∈ p.procs, body q → InspectedBody p q (CallFrame.infer p))
    (entry : p.findProc? root = some q) (impl : body q) :
    (∃ n, WellTyped p root n) ∧ (certify p root).isOk := by
  have had := check_published checked
  have bodies : Bodies p (CallFrame.infer p) := fun q m b =>
    had.recognized m b (check_inspectable checked plain uses_ suppliers m b (sites q m b))
  obtain ⟨member,name⟩ := findDecl?_member entry
  obtain ⟨n,ok⟩ := check_implicit_active checked mono plain uses_ suppliers bodies member impl
  rw [name] at ok
  exact ⟨⟨_,ok.typed⟩,certify_iff.mpr ⟨_,ok⟩⟩

end ViveProofs.Typing.Producer
