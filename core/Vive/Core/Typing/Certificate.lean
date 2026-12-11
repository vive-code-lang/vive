-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Faults
import Vive.Core.CallFrame.Model

/-! Infer typing contexts and validate the masks supplied with a resolved graph. -/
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

theorem Typable.implicit (h : Typable p root plan (contracts p plan) notes)
    (valid : Nominals.Admitted p.records) : Implicit p root plan notes := by
  obtain ⟨_,_,supplied⟩ := h.supplied
  exact ⟨valid,congrArg Notes.plan supplied,h.derived,h.typed⟩

theorem Implicit.typable (h : Implicit p root plan n) : ∃ m, Typable p root plan (contracts p plan) m := by
  obtain ⟨_,rfl,derived,typed⟩ := h
  obtain ⟨faulty,direct,covered⟩ := Faults.complete typed
  obtain ⟨permissions,shared,closed,valid⟩ := Contracts.complete covered
  let out := {n with faulty,permissions,shared}
  refine ⟨out,derived,⟨{out with grants := {}},?_,rfl⟩,valid⟩
  change contracts p n.plan n.frames = _
  rw [contracts,direct]
  exact closed

theorem certifyWith_sound (ok : certifyWith p root plan = .ok proof) : Implicit p root plan proof.val := by
  unfold certifyWith at ok
  split at ok
  · rename_i decls
    exact (checked_sound _ ok).implicit (Nominals.admits_iff.mp decls)
  · contradiction

theorem certifyWith_iff : (certifyWith p root plan).isOk ↔ ∃ n, Implicit p root plan n := by
  constructor
  · intro ok
    cases result : certifyWith p root plan with
    | error why => rw [result] at ok; contradiction
    | ok proof => exact ⟨proof.val,certifyWith_sound result⟩
  · rintro ⟨n,h⟩
    rw [certifyWith,if_pos (Nominals.admits_iff.mpr h.nominals),checked_iff]
    exact h.typable

instance : Decidable (∃ n, Implicit p root plan n) := decidable_of_iff _ certifyWith_iff

/-- The inferred annotations and their typing proof, or the first failed obligation. -/
abbrev CheckResult (p : Checked) (root : String) :=
  Certification.Result { notes // WellTyped p root notes }

def certify (p : Checked) (root : String) : CheckResult p root :=
  certifyWith p root (CallFrame.infer p)

abbrev TypedEntry (p : Checked) (name : String) := Result { notes // WellTyped p name notes }

abbrev Entries (p : Checked) := (name : String) → TypedEntry p name

def typedEntry (p : Checked) (name : String) : TypedEntry p name :=
  (certify p name).mapError (·.reason)

/-- One lazy check of all procedures. Only the entry proof changes per name. -/
structure Family (p : Checked) where
  root : String
  evidence : Thunk (TypedEntry p root)

def Family.prepare (p : Checked) (root : String) : Family p :=
  ⟨root, Thunk.mk fun _ => typedEntry p root⟩

def Family.select (initial : Family p) (name : String) : TypedEntry p name := do
  let evidence ← initial.evidence.get
  let some ⟨q,hit⟩ := (p.findProc? name).attach | throw s!"missing worker '{name}'"
  if h : body q then
    return ⟨evidence.val,{ evidence.property with entry := ⟨q,hit,h⟩ }⟩
  else throw s!"'{name}' has no ordinary worker"

theorem certify_iff : (certify p root).isOk ↔ ∃ n, Implicit p root (CallFrame.infer p) n :=
  certifyWith_iff

end Vive.Core.Typing
