-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Faults
import Vive.Core.Typing.Consequences

namespace Vive.Core.Typing

/-- Discover obligations only at reachable sites, propagating possible
    faults to named callers and alias restrictions to forwarded inputs. -/
def contracts (p : Checked) (plan : CallFrame.Plan) (frames : Frames) : Except Failure Notes := do
  let faulty ← Faults.collect p {plan,frames}
  Contracts.collect p {plan,frames,faulty}

/-- Every contract walk terminates, independently of whether the
    operand, protocol or structural permission checks will succeed. -/
theorem contracts_terminate (ok : Nominals.Admitted p.records) (plan : CallFrame.Plan) (frames : Frames) :
    ∃ n, contracts p plan frames = .ok n := by
  obtain ⟨faulty,direct⟩ := Faults.terminates p {plan,frames}
  obtain ⟨n,closed⟩ := Contracts.terminates ok {plan,frames,faulty}
  exact ⟨n,by rw [contracts,direct]; exact closed⟩

def certifyWith (p : Checked) (root : String) (plan : CallFrame.Plan) :=
  if Nominals.admits p.records then checked (inferWith p root plan (contracts p plan))
  else .error ⟨root,none,"growing recursive type argument"⟩

/-- All finite annotations except the preservation plan are existential.
    Frame contexts are justified by least extensions from the actual entries. -/
structure Implicit (p : Checked) (root : String) (plan : CallFrame.Plan) (n : Notes) : Prop where
  nominals : Nominals.Admitted p.records
  fixed : n.plan = plan
  contexts : Contexts p plan p.procs n.frames
  typed : WellTyped p root n

theorem certifyWith_sound (ok : certifyWith p root plan = .ok proof) : Implicit p root plan proof.val := by
  unfold certifyWith at ok
  split at ok
  · rename_i decls
    obtain ⟨derived,⟨_,_,supplied⟩,typed⟩ := checked_sound _ ok
    exact ⟨Nominals.admits_iff.mp decls,congrArg Notes.plan supplied,derived,typed⟩
  · contradiction

theorem certifyWith_iff : (certifyWith p root plan).isOk ↔ ∃ n, Implicit p root plan n := by
  constructor
  · intro ok
    cases result : certifyWith p root plan with
    | error why => rw [result] at ok; contradiction
    | ok proof => exact ⟨proof.val,certifyWith_sound result⟩
  · rintro ⟨n,growth,rfl,derived,typed⟩
    rw [certifyWith,if_pos (Nominals.admits_iff.mpr growth),checked_iff]
    obtain ⟨faulty,direct,covered⟩ := Faults.complete typed
    obtain ⟨permissions,shared,closed,valid⟩ := Contracts.complete covered
    let out := {n with faulty,permissions,shared}
    refine ⟨out,derived,⟨{out with grants := {}},?_,rfl⟩,valid⟩
    change contracts p n.plan n.frames = _
    rw [contracts,direct]
    exact closed

instance : Decidable (∃ n, Implicit p root plan n) := decidable_of_iff _ certifyWith_iff

def certify (p : Checked) (root : String) : Except Failure { notes // WellTyped p root notes } :=
  certifyWith p root (CallFrame.infer p)

theorem certify_iff : (certify p root).isOk ↔ ∃ n, Implicit p root (CallFrame.infer p) n :=
  certifyWith_iff

/-- The actual reader's table, including both ordinary exits of every
    recursive call, is a fixed point with a finite derivation. -/
theorem certified_procedure (ok : certify p root = .ok proof) (member : q ∈ p.procs) (impl : body q) :
    let g := env p q.decl proof.val.plan
    ∃ t, proof.val.frames[q.decl.name]? = some t ∧ Flow.Inferred g q.code t ∧
      Flow.Principal g q.code t := by
  have data := certifyWith_sound ok
  have same := data.fixed
  obtain ⟨t,atPC,path⟩ := data.contexts.procedure proof.property.procedures member impl
  have fits := Flow.explicit proof.property member impl
  have table : proof.val.point q.decl.name = Flow.lookup t := by
    funext pc
    simp [Notes.point,atPC,Flow.lookup]
  rw [table,same] at fits
  rw [same]
  exact ⟨t,atPC,path,Flow.principal path fits.scope⟩

end Vive.Core.Typing
